from django.urls import path

from . import views

urlpatterns = [
    path("leave/<int:request_id>/approve/", views.approve_leave),
]
