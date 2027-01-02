@echo off
node "%~dp0quint-readiness-wrapper.js" %*
exit /b %ERRORLEVEL%
