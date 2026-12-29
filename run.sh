#!/bin/sh
# Keeps the bot running: starts it again if it crashes or gets killed. Only one copy can run.
# Start:  setsid -f sh run.sh >>bot.log 2>&1      Stop: kill the run.sh process first, then main.py
cd "$(dirname "$0")" || exit 1
exec 9>/tmp/vion-bot.lock
flock -n 9 || { echo "already running"; exit 1; }
PY=python3
[ -x .venv/bin/python ] && PY=.venv/bin/python
while true; do
    "$PY" -u main.py 9>&-
    echo "bot stopped (exit $?), starting again in 3 s"
    sleep 3
done
