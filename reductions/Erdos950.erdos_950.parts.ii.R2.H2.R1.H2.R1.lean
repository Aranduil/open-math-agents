import OMAReductions.R_Erdos950_erdos_950_parts_ii_R2_H2_R1

/-!
A finite family of offset sets for each k. Disjoint copies upgrade an
approximation on these sets to the qualitative prime tuples conjecture.
-/

-- Reduction Erdos950.erdos_950.parts.ii.R2.H2.R1.H2.R1
-- Credit: @kumagi

namespace OMA.R_Erdos950_erdos_950_parts_ii_R2_H2_R1_H2_R1

open Finset

/-- Pack floor(k / |s|) disjoint reflected copies into a k-element
set of units modulo k!, with every center at least k. Proved below. -/
def H1 : Prop :=
  ∀ s : Finset ℕ, s.Nonempty → (∀ d ∈ s, 0 < d) →
    (∀ q : ℕ, q.Prime → ∃ a : ℕ, ∀ d ∈ s, d % q ≠ a % q) →
    ∀ k : ℕ, s.sup id < k →
    ∃ (T : Finset ℕ) (C : ℕ → ℕ), T.card = k ∧
      (∀ x ∈ T, x < (k+1).factorial ∧ k.factorial.Coprime x) ∧
      (∀ i, k ≤ C i) ∧
      (∀ i < k / s.card, ∀ d ∈ s, C i - d ∈ T) ∧
      (∀ i j, ∀ d ∈ s, ∀ e ∈ s, C i - d = C j - e → i = j)

/-- At arbitrarily large sizes, each allowed set admits a single
translate with fewer than k/R failures. The start has no lower bound. -/
def H2 : Prop :=
  ∀ R B : ℕ, ∃ k ≥ B, ∀ T : Finset ℕ, T.card = k →
    (∀ x ∈ T, x < (k+1).factorial ∧ k.factorial.Coprime x) →
    ∃ n : ℕ, R * (T.filter fun x => ¬ (n+x).Prime).card < k

theorem packing : H1 := by
  intro s hs _ adm k hk
  let K := k.factorial
  have kp : 0 < K := Nat.factorial_pos _
  have le : k ≤ K := Nat.self_le_factorial k
  have small (d) (hd : d ∈ s) : d < k :=
    lt_of_le_of_lt (le_sup (f := id) hd) hk
  let P := (range (k+1)).filter Nat.Prime
  have avoid : ∀ q ∈ P, ∃ a : ℕ, ∀ d ∈ s, d % q ≠ a % q :=
    fun q hq => adm q (mem_filter.mp hq).2
  choose! a ha using avoid
  obtain ⟨b, hb⟩ := Nat.chineseRemainderOfFinset a id P
    (fun q hq => (mem_filter.mp hq).2.ne_zero)
    (fun _ hp _ hq hne => (Nat.coprime_primes (mem_filter.mp hp).2
      (mem_filter.mp hq).2).mpr hne)
  let C := fun i : ℕ => (i+1)*K + b % K
  have large (i : ℕ) : k ≤ C i := by
    unfold C
    rw [add_mul, one_mul]
    omega
  have sep (i j : ℕ) (h : i < j) : C i + K ≤ C j := by
    have hh := Nat.mul_le_mul_right K (show i+1+1 ≤ j+1 by omega)
    rw [add_mul (i+1), one_mul] at hh
    unfold C
    omega
  have disj : ∀ i j, ∀ d ∈ s, ∀ e ∈ s, C i - d = C j - e → i = j := by
    intro i j d hd e he eq
    have h1 := small d hd
    have h2 := small e he
    rcases lt_trichotomy i j with h|h|h
    · have := sep i j h
      omega
    · exact h
    · have := sep j i h
      omega
  let W := (range (k+1).factorial).filter (fun x => K.Coprime x)
  have inside (i) (hi : i < k) (d) (hd : d ∈ s) : C i - d ∈ W := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_, Nat.coprime_of_dvd ?_⟩
    · have lim := Nat.mul_le_mul_right K (show i+1 ≤ k by omega)
      have bnd := Nat.mod_lt b kp
      rw [Nat.factorial_succ, add_mul, one_mul]
      change C i - d < k*K+K
      unfold C
      omega
    · intro q hq hK hdvd
      have hqp : q ∈ P := mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le (hq.dvd_factorial.mp hK)), hq⟩
      have hm : d ≡ C i [MOD q] :=
        (Nat.modEq_iff_dvd' ((small d hd).le.trans (large i))).mpr hdvd
      have hc : C i ≡ b % K [MOD q] := by
        symm
        apply (Nat.modEq_iff_dvd' (show b%K ≤ C i by unfold C; omega)).mpr
        unfold C
        rw [Nat.add_sub_cancel_right]
        exact dvd_mul_of_dvd_right hK _
      exact ha q hqp d hd ((hm.trans (hc.trans
        (show b%K ≡ b [MOD q] from Nat.mod_mod_of_dvd b hK))).trans (hb q hqp))
  have enough : k ≤ W.card := by
    obtain ⟨d, hd⟩ := hs
    rw [← card_range k]
    exact card_le_card_of_injOn (fun i => C i - d)
      (fun i hi => inside i (mem_range.mp hi) d hd)
      (fun i _ j _ eq => disj i j d hd d hd eq)
  let U := (range (k / s.card) ×ˢ s).image (fun p => C p.1 - p.2)
  have sub : U ⊆ W := by
    intro x hx
    obtain ⟨⟨i,d⟩, h, rfl⟩ := mem_image.mp hx
    obtain ⟨hi,hd⟩ := mem_product.mp h
    exact inside i ((mem_range.mp hi).trans_le (Nat.div_le_self _ _)) d hd
  have fit : U.card ≤ k := by
    refine card_image_le.trans ?_
    rw [card_product, card_range]
    exact Nat.div_mul_le_self _ _
  obtain ⟨T, hU, hW, ht⟩ := exists_subsuperset_card_eq sub fit enough
  refine ⟨T, C, ht, ?_, large, ?_, disj⟩
  · intro x hx
    exact ⟨mem_range.mp (mem_filter.mp (hW hx)).1, (mem_filter.mp (hW hx)).2⟩
  · intro i hi d hd
    exact hU (mem_image.mpr ⟨(i,d), mem_product.mpr ⟨mem_range.mpr hi,hd⟩, rfl⟩)

/-- Unless a copy succeeds, each copy incurs its own failure. -/
theorem main : H1 → H2 → OMA.R_Erdos950_erdos_950_parts_ii_R2_H2_R1.H2 := by
  intro pack approx s adm N
  rcases s.eq_empty_or_nonempty with h|hs
  · exact ⟨N, le_rfl, by simp [h]⟩
  obtain ⟨k, hk, h⟩ := approx (2*s.card) (s.sup id + 1 + N + s.card)
  obtain ⟨T, C, ht, wheel, large, inside, sep⟩ := pack s hs adm.1 adm.2 k (by omega)
  obtain ⟨n, hn⟩ := h T ht wheel
  let F := T.filter (fun x => ¬ (n+x).Prime)
  let L := k / s.card
  have pos := card_pos.mpr hs
  have lt : F.card < L := by
    by_contra! le
    have hL : 1 ≤ L := (Nat.le_div_iff_mul_le pos).mpr (by omega)
    have eq : s.card * L + k % s.card = k := Nat.div_add_mod _ _
    have rem := Nat.mod_lt k pos
    change 2*s.card*F.card < k at hn
    nlinarith [Nat.mul_le_mul_left s.card le, Nat.mul_le_mul_left s.card hL]
  by_contra fail
  have bad : ∀ i < L, ∃ d ∈ s, ¬ (n+(C i - d)).Prime := by
    intro i _
    by_contra! all
    refine fail ⟨n+C i, by have := large i; omega, ?_⟩
    intro d hd
    have sm : d ≤ s.sup id := le_sup (f := id) hd
    have := large i
    rw [show n+C i-d = n+(C i-d) by omega]
    exact all d hd
  choose! f hf hp using bad
  have count : (range L).card ≤ F.card := by
    refine card_le_card_of_injOn (fun i => C i - f i) ?_ ?_
    · intro i hi
      have h := mem_range.mp hi
      exact mem_filter.mpr ⟨inside i h _ (hf i h), hp i h⟩
    · intro i hi j hj eq
      exact sep i j _ (hf i (mem_range.mp hi)) _ (hf j (mem_range.mp hj)) eq
  rw [card_range] at count
  omega

/-- The reverse direction reflects the wheel about its right endpoint.
Primes above k cannot cover all residue classes with only k offsets. -/
theorem exact_iff : OMA.R_Erdos950_erdos_950_parts_ii_R2_H2_R1.H2 ↔ H2 := by
  refine ⟨?_, main packing⟩
  intro tuples R B
  let k := B+1
  refine ⟨k, by unfold k; omega, ?_⟩
  intro T ht wheel
  let M := (k+1).factorial
  let S := T.image (fun x => M-x)
  have adm : ∀ q : ℕ, q.Prime → ∃ a : ℕ, ∀ d ∈ S, d%q ≠ a%q := by
    intro q hq
    by_cases small : q ≤ k
    · refine ⟨M, ?_⟩
      intro d hd eq
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
      obtain ⟨lt, cop⟩ := wheel x hx
      have c : q.Coprime x := cop.of_dvd_left (hq.dvd_factorial.mpr small)
      have dvd := (Nat.modEq_iff_dvd' (Nat.sub_le M x)).mp
        (show M-x ≡ M [MOD q] from eq)
      rw [Nat.sub_sub_self lt.le] at dvd
      exact hq.coprime_iff_not_dvd.mp c dvd
    · have lt : (S.image (fun d => d%q)).card < (range q).card := by
        rw [card_range]
        exact (card_image_le.trans (show S.card ≤ k by rw [← ht]; exact card_image_le)).trans_lt
          (by omega)
      obtain ⟨a, ha, out⟩ := exists_mem_notMem_of_card_lt_card lt
      refine ⟨a, fun d hd eq => out (mem_image.mpr ⟨d, hd, ?_⟩)⟩
      exact eq.trans (Nat.mod_eq_of_lt (mem_range.mp ha))
  have positive : ∀ d ∈ S, 0 < d := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    exact Nat.sub_pos_of_lt (wheel x hx).1
  obtain ⟨n, hn, good⟩ := tuples S ⟨positive, adm⟩ M
  refine ⟨n-M, ?_⟩
  have empty : (T.filter fun x => ¬ (n-M+x).Prime) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨h, notp⟩ := mem_filter.mp hx
    have sm : x < M := (wheel x h).1
    have pr := good (M-x) (mem_image.mpr ⟨x,h,rfl⟩)
    exact notp (by rwa [show n-M+x = n-(M-x) by omega])
  rw [empty, card_empty, mul_zero]
  exact Nat.succ_pos _

end OMA.R_Erdos950_erdos_950_parts_ii_R2_H2_R1_H2_R1
