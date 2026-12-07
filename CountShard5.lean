module

public import StrongCertificate

@[expose] public section

namespace MathLab.Sidon.Strong

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem chunk_100 : countFastChunk 100 20 = 5988612 := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem chunk_260 : countFastChunk 260 20 = 5851215 := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem chunk_420 : countFastChunk 420 20 = 5594956 := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem chunk_580 : countFastChunk 580 20 = 5165816 := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem chunk_740 : countFastChunk 740 20 = 4533546 := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem chunk_900 : countFastChunk 900 20 = 3707326 := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem chunk_1060 : countFastChunk 1060 20 = 2734149 := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem chunk_1220 : countFastChunk 1220 20 = 199385 := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem chunk_1380 : countFastChunk 1380 20 = 58170 := by decide

end MathLab.Sidon.Strong
