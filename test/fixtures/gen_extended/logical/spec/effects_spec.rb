require_relative "../effects"
RSpec.describe Booking do
  it { expect { Booking.reserve(1) }.to change { Booking.count }.by(1).or change { Booking.count }.by(2) }
  it { expect { Booking.reserve(2) }.to change { Booking.count }.by(1).or change { Booking.count }.by(2) }
end
