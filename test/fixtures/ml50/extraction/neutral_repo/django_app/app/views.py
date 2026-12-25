from django.http import HttpResponse
from django.views.decorators.http import require_POST

from .models import LeaveRequest


@require_POST
def approve_leave(request, request_id):
    leave = LeaveRequest.objects.get(pk=request_id)
    if leave.days <= 0:
        return HttpResponse("days must be positive", status=422)
    return HttpResponse("approved")
