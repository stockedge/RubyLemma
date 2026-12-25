import json
import os
import sys

sys.path.insert(0, os.getcwd())
os.environ["DJANGO_SETTINGS_MODULE"] = "config.settings"
import django
django.setup()
from django.db import connection
from django.test import Client
from app.models import LeaveRequest

with connection.schema_editor() as editor:
    editor.create_model(LeaveRequest)
client = Client()
for days in (1, 0):
    record = LeaveRequest.objects.create(days=days, reason="fixture")
    response = client.post(f"/leave/{record.pk}/approve/")
    print(json.dumps([days, response.status_code, response.content == b"approved"]))
