"""bdiag.py: reproduce the first law failure of bstress (seed 22, real img) and print the mechanism."""
import sys, os
os.environ.setdefault("MAXSZ", "60")
src = open("bstress.py").read()
src = src.replace('            bad += 1\n            if bad <= 3:', '            bad += 1\n            if bad == 1:\n                DIAG(x, y, z, a, p, c, d, v)\n            if bad <= 0:')
src = src.replace("bad = 0; n = 0;", "exec(open('bdiag_fn.py').read())\nbad = 0; n = 0;")
sys.argv = [sys.argv[0], "22", "400000", "real"]
exec(src)
