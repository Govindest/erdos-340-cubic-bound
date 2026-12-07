module

public import StrongCertificate

@[expose] public section

namespace MathLab.Sidon.Strong

theorem countFastChunk_append (start rows nextRows : ℕ) :
    countFastChunk start (rows + nextRows) =
      countFastChunk start rows + countFastChunk (start + rows) nextRows := by
  unfold countFastChunk
  rw [← List.range'_append (s := start) (m := rows) (n := nextRows) (step := 1),
    List.map_append, List.sum_append, Nat.one_mul]

end MathLab.Sidon.Strong
