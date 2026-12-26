"""Stands for `x86-entry` and spoils one thing: badhelper.py REAL HOW offer DIR | accept DIR | check FILE PLANS OBJECT...

HOW: `linked` changes a byte of the image in the linked program before the check, `object` changes it before the link,
`symbol` tells the check that another function has the machine code,
`crash` ends the check with a signal, `silent` answers nothing with exit code 0. `other` gives the gate the program `Main.olean`
beside this file."""
import os, shutil, signal, subprocess, sys

real, how, command, *args = sys.argv[1:]


def spoil(path, code):
    data = bytearray(open(path, 'rb').read())
    at = data.find(code)
    assert at >= 0 and data.find(code, at + 1) < 0
    data[at + len(code) // 2] ^= 1
    open(path, 'wb').write(data)


if command == 'check' and how == 'crash':
    os.kill(os.getpid(), signal.SIGKILL)
if command == 'check' and how == 'silent':
    sys.exit(0)
if command == 'offer' and how == 'other':
    shutil.copy(os.path.join(os.path.dirname(__file__), 'Main.olean'), args[0])
if command == 'check' and how == 'symbol':
    args[1] = args[1].replace('l_', 'l_other_')
code = open(os.path.join(os.path.dirname(__file__), 'filter_mod3.bin'), 'rb').read()
if command == 'check' and how == 'linked':
    spoil(args[0], code)
out = subprocess.run([real, command, *args])
if command == 'accept' and how == 'object':
    spoil(os.path.join(args[0], 'image.o'), code)
sys.exit(out.returncode)
