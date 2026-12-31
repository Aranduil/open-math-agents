import OMAReductions.R_oeis_a066023_R4_H1_R1_H1_R1_H1_R1_H1_R1

-- Credit: @BAIPIAOKER
-- OEIS A066023, the remaining n > 300 branch with 3 ≤ A-L ≤ 32.
-- The height argument uses the primitive direction of the upstream R4
-- reduction. We use the one-row Smith factor calculation of simultaneous
-- adelic comparison (OpenAI, 14 Dec 2026), proved here over the integers.

namespace SeventhPowerProjection

-- Regard [S,A^3*F] as an integral row, with S=A*n^2+L and F=Φ₁₄(n).
-- Its Smith factor S is unchanged on subtracting a multiple of column one
-- and reversing the sign of column two. This leaves a linear entry in n.
private theorem row_dvd {n A L D d : ℕ} (hn : 1 < n) (hd : A = L+d)
    (hD : n+1 ∣ D) (he : n^7+1 = D*(A*n^2+L)) :
    A*n^2+L ∣ A*(A*d+L^2)*(n-1)+L^3 := by
  obtain ⟨b, rfl⟩ := hD
  rw [← Int.natCast_dvd_natCast]
  push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
  have hbase : (n:ℤ)^7+1 = ((n:ℤ)+1)*b*((A:ℤ)*n^2+L) := by exact_mod_cast he
  have hf : (n:ℤ)^6-n^5+n^4-n^3+n^2-n+1 = b*((A:ℤ)*n^2+L) := by
    apply mul_left_cancel₀ (by positivity : (n:ℤ)+1 ≠ 0)
    linear_combination hbase
  have ht : (A:ℤ)*d+L^2=(A:ℤ)^2-A*L+L^2 := by
    rw [hd]
    push_cast
    ring
  rw [ht]
  refine ⟨((A:ℤ)*n^2)^2-L*(A*n^2)+L^2+
    (1-(n:ℤ))*A*(A*n^2+A-L)-(A:ℤ)^3*b, ?_⟩
  linear_combination -(A:ℤ)^3 * hf

-- L is invertible modulo A, so only one value of the second entry
-- divided by S can lie in the real interval [0,A).
private theorem quotient_mod {A L T n q : ℕ} (hp : A.Coprime L) (hq : q < A)
    (he : A*T*(n-1)+L^3 = (A*n^2+L)*q) : q = L^2 % A := by
  have hm : q*L ≡ L^2*L [MOD A] := by
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨(n:ℤ)^2*q - (T:ℤ)*((n-1:ℕ):ℤ), ?_⟩
    have h : (A:ℤ)*T*((n-1:ℕ):ℤ)+L^3 = ((A:ℤ)*n^2+L)*q := by exact_mod_cast he
    push_cast
    linear_combination h
  have h : q % A = L^2 % A := Nat.ModEq.cancel_right_of_coprime hp hm
  rwa [Nat.mod_eq_of_lt hq] at h

-- No bounds on the size of n or the gap d enter this reconstruction.
private theorem recover {n A L D d : ℕ} (hl : 0 < L)
    (hd : A = L+d) (ha : A < n)
    (hp : A.Coprime L) (hs : n*A < L^3)
    (hD : n+1 ∣ D) (he : n^7+1 = D*(A*n^2+L)) :
    let T := A*d+L^2
    let q := L^2 % A
    T / q = n ∧ A*T*(n-1)+L^3 = (A*n^2+L)*q := by
  let T := A*d+L^2
  obtain ⟨q,hq⟩ := row_dvd (by omega : 1 < n) hd hD he
  change A*T*(n-1)+L^3 = (A*n^2+L)*q at hq
  have hq0 : 0 < q := by
    by_contra! h
    rw [show q = 0 by omega, mul_zero] at hq
    have : 0 < L^3 := by positivity
    omega
  have ht : A*T = d*(A^2+L^2)+L^3 := by unfold T; rw [hd]; ring
  have ht' : T+L*d = A^2 := by unfold T; rw [hd]; ring
  have hn' : n-1+1=n := by omega
  have heq : A*n*(q*n)+L*q+d*(A^2+L^2) = A*n*T := by
    calc
      _ = (A*n^2+L)*q+d*(A^2+L^2) := by ring
      _ = A*T*(n-1)+A*T := by rw [← hq]; omega
      _ = A*T*(n-1+1) := by ring
      _ = A*n*T := by rw [hn']; ring
  have hlow : q*n < T := by
    suffices A*n*(q*n) < A*n*T from Nat.lt_of_mul_lt_mul_left this
    have : 0 < L*q := by positivity
    omega
  have hqA : q < A := by
    by_contra! h
    have hm : A^2 ≤ q*n := by rw [sq]; exact Nat.mul_le_mul h ha.le
    omega
  have hgap : q*(A+L) < L^3 := by
    have hsq : A^2 ≤ L^3 := by
      rw [sq]
      exact (Nat.mul_le_mul_right A ha.le).trans hs.le
    suffices n*(q*(A+L)) < n*L^3 from Nat.lt_of_mul_lt_mul_left this
    calc
      _ = q*n*(A+L) := by ring
      _ < T*(A+L) := Nat.mul_lt_mul_of_pos_right hlow (by positivity)
      _ = A^3+L^3 := by unfold T; rw [hd]; ring
      _ = A*A^2+L^3 := by ring
      _ ≤ A*L^3+L^3 := Nat.add_le_add_right (Nat.mul_le_mul_left A hsq) _
      _ = (A+1)*L^3 := by ring
      _ ≤ n*L^3 := Nat.mul_le_mul_right _ ha
  have hhigh : T < q*(n+1) := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left (A*(n-1)) h
    have hh : A*(n-1)*(q*(n+1))+q*(A+L) = (A*n^2+L)*q := by
      calc
        _ = (A*((n-1)+1)^2+L)*q := by
          have : n+1=(n-1)+2 := by omega
          rw [this]
          ring
        _ = _ := by rw [hn']
    rw [show A*(n-1)*T = A*T*(n-1) by ring] at hmul
    omega
  have hm := quotient_mod hp hqA hq
  change T / (L^2 % A) = n ∧ A*T*(n-1)+L^3 = (A*n^2+L)*(L^2 % A)
  rw [← hm]
  refine ⟨le_antisymm ?_ ?_, hq⟩
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hq0).mpr (by rwa [mul_comm]))
  · exact (Nat.le_div_iff_mul_le hq0).mpr (by rw [mul_comm]; exact hlow.le)

-- Across all gaps there are 10910 pairs. Each tests a single candidate,
-- even if the original upper bound on n is omitted.
private def test (d L : ℕ) : Bool :=
  let A := L+d
  let T := A*d+L^2
  let q := L^2 % A
  let n := T / q
  decide (n ≤ 300) || (A*T*(n-1)+L^3 != (A*n^2+L)*q)

private def tests (d : ℕ) : Bool :=
  (List.range' 1 (d^2-d)).all (test d)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem table : (List.range' 3 30).all tests = true := by
  decide +kernel

private theorem exclude {n A L D : ℕ} (hn : 300 < n) (hl : 0 < L)
    (hp : A.Coprime L) (ha : A < n) (hs : n*A < L^3)
    (hD : n+1 ∣ D) (he : n^7+1 = D*(A*n^2+L))
    (hd0 : L+3 ≤ A) (hsize : A ≤ (A-L)^2) (hu : A ≤ L+32) : False := by
  let d := A-L
  have hd : A = L+d := by unfold d; omega
  have hr : d ∈ List.range' 3 30 := List.mem_range'_1.mpr (by omega)
  have hL : L ∈ List.range' 1 (d^2-d) := by
    apply List.mem_range'_1.mpr
    change A ≤ d^2 at hsize
    omega
  have htest := List.all_eq_true.mp (List.all_eq_true.mp table d hr) L hL
  obtain ⟨hnq, hM⟩ := recover hl hd ha hp hs hD he
  unfold test at htest
  dsimp only at htest
  rw [← hd, hnq, hM] at htest
  simp [Nat.not_le.mpr hn] at htest

end SeventhPowerProjection

theorem OMA.solution : OMA.R_oeis_a066023_R4_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro n A L D k hn _ hl _ hp ha _ hs _ _ hD he _ _ _ _ _ _ hd0 hsize _ hu
  exact (SeventhPowerProjection.exclude hn hl hp ha hs hD he hd0 hsize hu).elim
