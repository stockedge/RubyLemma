from django.core.validators import MinValueValidator
from django.db import models


class LeaveRequest(models.Model):
    days = models.IntegerField(validators=[MinValueValidator(1)])
    reason = models.CharField(max_length=200)
