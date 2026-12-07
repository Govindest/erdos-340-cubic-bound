module

public import StrongCertificate

@[expose] public section

namespace MathLab.Sidon.Strong

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem chunk_80 : countFastChunk 80 20 = 5999560 := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem chunk_240 : countFastChunk 240 20 = 5872380 := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem chunk_400 : countFastChunk 400 20 = 5636166 := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem chunk_560 : countFastChunk 560 20 = 5229622 := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem chunk_720 : countFastChunk 720 20 = 4624118 := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem chunk_880 : countFastChunk 880 20 = 3820091 := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem chunk_1040 : countFastChunk 1040 20 = 2862190 := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem chunk_1200 : countFastChunk 1200 20 = 247355 := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem chunk_1360 : countFastChunk 1360 20 = 70544 := by decide

end MathLab.Sidon.Strong
