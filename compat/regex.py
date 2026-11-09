"""Lab-local stand-in for the third-party `regex` package.

Since 2026-11-09 ~02:25 Windows Application Control blocks the package's native extension (_regex.pyd; also
libz3.dll) on this machine.  The lab does not try to load, unblock or re-sign the blocked file and changes no system
setting; instead, lab processes put lab/compat first on PYTHONPATH so that `import regex` resolves to this module,
which re-exports the standard-library `re` (part of the signed Python runtime).  transformers' import-time uses of
`regex` (utils/auto_docstring.py) are plain `re`-compatible patterns; Qwen3 tokenisation runs in the `tokenizers`
library, which is unaffected.
"""
from re import *  # noqa: F401,F403
from re import __all__  # noqa: F401
