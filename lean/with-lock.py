#!/usr/bin/env python3
"""Run under the sprint's shared directory lock or its existing flock file."""
import fcntl
import os
import subprocess
import sys
import time

path = "/tmp/math-sprint-lean-build.lock"
while True:
    try:
        os.mkdir(path)
    except FileExistsError:
        try:
            fd = os.open(path, os.O_RDWR)
        except (FileNotFoundError, IsADirectoryError):
            time.sleep(1)
            continue
        with os.fdopen(fd, "r+b") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            held = os.fstat(lock.fileno())
            try:
                named = os.stat(path)
            except FileNotFoundError:
                continue
            if (held.st_dev, held.st_ino) != (named.st_dev, named.st_ino):
                continue
            sys.exit(subprocess.call(sys.argv[1:]))
    else:
        try:
            code = subprocess.call(sys.argv[1:])
        finally:
            os.rmdir(path)
        sys.exit(code)
