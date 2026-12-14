#!/bin/bash
# Pocket Slicer scanner: runs in the yeicor/colmap-openmvs CPU image as a second TrueNAS app.
# Watches the shared scans folder; each scan folder the slicer marks "queued" goes through
# COLMAP + OpenMVS (the image's own /entrypoint.sh). The slicer turns the result into an STL.
S="${SCANS:-/app/scans}"
mkdir -p "$S"
echo "Pocket Slicer scanner watching $S"

# heartbeat, so the app knows the scanner is running even during a long scan
( while true; do date +%s > "$S/.alive"; sleep 30; done ) &

while true; do
  for d in "$S"/*/; do
    d="${d%/}"
    [ -f "$d/queued" ] || continue
    rm -f "$d/queued"
    echo running > "$d/state"
    touch "$d/started"
    echo "$(date) scanning $d"
    if nice -n 10 /bin/bash "${ENTRYPOINT:-/entrypoint.sh}" "$d" > "$d/log.txt" 2>&1; then
      find "$d" -type f \( -iname '*.ply' -o -iname '*.obj' \) -newer "$d/started" \
        -not -path "$d/images/*" -not -path "$d/videos/*" -printf '%T@ %p\n' 2>/dev/null | sort -rn | cut -d' ' -f2- > "$d/meshes.txt"
      echo done > "$d/state"
      echo "$(date) finished $d ($(wc -l < "$d/meshes.txt") mesh files)"
    else
      echo failed > "$d/state"
      echo "$(date) failed $d"
    fi
  done
  sleep 10
done
