#!/usr/bin/env python
"""Neutral Django fixture entry point."""
import os
import sys


def main():
    os.environ.setdefault("DJANGO_SETTINGS_MODULE", "config.settings")
    print("neutral fixture")


if __name__ == "__main__":
    sys.exit(main())
