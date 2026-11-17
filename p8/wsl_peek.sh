#!/bin/bash
# What does Vampire print with --show_active on?  (format check on a toy law; nothing else)
cd /tmp
printf 'fof(e0,axiom,![X,Y]:(X=m(m(Y,X),X))).\nfof(nt,axiom,?[U,V]: U != V).\n' > p8_active.p
~/p8bin/vampire -sa otter --show_active on -t 1 p8_active.p 2>&1 | head -14
echo ...
~/p8bin/vampire -sa otter --show_active on -t 1 p8_active.p 2>&1 | tail -6
