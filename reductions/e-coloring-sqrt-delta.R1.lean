import OMAStatements.S_e_coloring_sqrt_delta

-- Reduction e-coloring-sqrt-delta.R1 of (Δ+1)-colouring below √Δ dependence
-- Credit: @thatoneguy006
-- Source: TCS-0524. Thanks to @huynd2210 for the transition model and
-- @Allknowingroger for earlier work on palette avoidance.
-- List-colouring bound: Fuchs and Kuhn, arXiv:2610.16575, Theorem 1.1.

namespace OMA.R_e_coloring_sqrt_delta_R1

open OMA.S_e_coloring_sqrt_delta

/-- The main open algorithmic step. Freeze any proper partial colouring
leaving polynomially smaller degree among the blanks. The extra value
Δ+1 denotes a blank. There is no bound on the number of blanks, and
no requirement to divide the original palette among the two parts. -/
def H1 : Prop :=
  ∃ (q : ℕ) (A : Rule) (C : ℕ), 5 ≤ q ∧ Computable A ∧ 0 < C ∧
    ∀ (n Δ : ℕ) (P : Ports n) (uid : Fin n → ℕ), 1 ≤ n → 2 ≤ Δ →
      Valid P uid → (∀ i, (P i).length ≤ Δ) →
      ∃ x : Fin n → ℕ,
        (∀ i, (run A P (initial P uid Δ) (deadline C n Δ (1 / (q : ℝ))) i).2.2 =
          some (x i)) ∧
        (∀ i, x i ≤ Δ + 1) ∧
        (∀ i, ∀ j ∈ P i, x i ≠ Δ + 1 → x j ≠ Δ + 1 → x i ≠ x j) ∧
        ∀ i, x i = Δ + 1 →
          (((P i).filter fun j => decide (x j = Δ + 1)).length : ℝ) ≤
            (Δ : ℝ) ^ ((1 : ℝ) - 4 / (q : ℝ))

/-- Independently colour an arbitrary active induced graph from lists
with one more distinct colour than its local degree. The square root
of the active degree bound has exponent 1/2 - 2/q, leaving 1/q to pay
for logarithmic palette dependence in the Fuchs–Kuhn algorithm.
Inactive processors can return any natural number. -/
def H2 : Prop :=
  ∀ q : ℕ, 5 ≤ q → ∃ (B : Rule) (K : ℕ), Computable B ∧ 0 < K ∧
    ∀ (n Δ : ℕ) (P : Ports n) (uid : Fin n → ℕ) (b : Fin n → Bool)
      (L : Fin n → List ℕ), 1 ≤ n → 2 ≤ Δ → Valid P uid → (∀ i, (P i).length ≤ Δ) →
      (∀ i, b i = true → (((P i).filter b).length : ℝ) ≤ (Δ : ℝ) ^ ((1 : ℝ) - 4 / (q : ℝ))) →
      (∀ i, b i = true → ((P i).filter b).length < (L i).toFinset.card) →
      (∀ i, ∀ c ∈ L i, c < Δ + 1) →
      ∃ y : Fin n → ℕ,
        (∀ i, (run B P (fun v => initial P uid Δ v ++ [if b v then 1 else 0] ++ L v)
          (deadline K n Δ (1 / (q : ℝ))) i).2.2 = some (y i)) ∧
        (∀ i, b i = true → y i ∈ L i) ∧
        ∀ i, ∀ j ∈ P i, b i = true → b j = true → y i ≠ y j

/-- Uniform two-phase simulation. Save the first answers, exchange them
in one round, delete neighbour colours and start B with an activity bit
and the resulting list. The first cutoff is computable by comparing
integer powers because the exponent saving is the reciprocal of q.
The compiler need not know when B will finish. -/
def H3 : Prop :=
  ∀ (A B : Rule) (C q : ℕ), Computable A → Computable B → 5 ≤ q →
    ∃ F : Rule, Computable F ∧
      ∀ (n Δ : ℕ) (P : Ports n) (uid : Fin n → ℕ), 1 ≤ n → 2 ≤ Δ →
        Valid P uid → (∀ i, (P i).length ≤ Δ) →
        let t := deadline C n Δ (1 / (q : ℝ))
        ∀ x : Fin n → ℕ, (∀ i, (run A P (initial P uid Δ) t i).2.2 = some (x i)) →
          ∃ L : Fin n → List ℕ,
            (∀ i c, c ∈ L i ↔ c < Δ + 1 ∧ ∀ j ∈ P i, x j ≠ c) ∧
            ∀ (s : ℕ) (y : Fin n → ℕ),
              (∀ i, (run B P (fun v => initial P uid Δ v ++
                [if x v = Δ + 1 then 1 else 0] ++ L v) s i).2.2 = some (y i)) →
              ∀ i, (run F P (initial P uid Δ) (t + 1 + s) i).2.2 =
                some (if x i = Δ + 1 then y i else x i)

lemma answer_persists {n : ℕ} {A : Rule} {P : Ports n} {input : Fin n → List ℕ}
    {t u a : ℕ} {i : Fin n} (h : (run A P input t i).2.2 = some a) (htu : t ≤ u) :
    (run A P input u i).2.2 = some a := by
  induction u, htu using Nat.le_induction with
  | base => exact h
  | succ u _ ih => simp only [run, ih]

lemma palette_slack {n : ℕ} (Δ : ℕ) (N : List (Fin n)) (x : Fin n → ℕ)
    (L : List ℕ) (hd : N.length ≤ Δ)
    (hl : ∀ c, c ∈ L ↔ c < Δ + 1 ∧ ∀ j ∈ N, x j ≠ c) :
    (N.filter fun j => decide (x j = Δ + 1)).length < L.toFinset.card := by
  let b := fun j => decide (x j = Δ + 1)
  let used := (N.filter fun j => !b j).map x
  have sub : Finset.range (Δ + 1) \ used.toFinset ⊆ L.toFinset := by
    intro c hc
    obtain ⟨hr, hu⟩ := Finset.mem_sdiff.mp hc
    have hlt := Finset.mem_range.mp hr
    refine List.mem_toFinset.mpr ((hl c).mpr ⟨hlt, ?_⟩)
    intro j hj he
    apply hu
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    exact ⟨j, List.mem_filter.mpr ⟨hj, by simp [b, he, hlt.ne]⟩, he⟩
  apply lt_of_lt_of_le _ (Finset.card_le_card sub)
  apply lt_of_lt_of_le _ (Finset.le_card_sdiff _ _)
  rw [Finset.card_range]
  have hsize : used.toFinset.card ≤ (N.filter fun j => !b j).length := by
    simpa only [used, List.length_map] using used.toFinset_card_le
  have hsum := List.length_eq_length_filter_add (l := N) b
  change (N.filter b).length < Δ + 1 - used.toFinset.card
  omega

lemma two_deadlines (C K n Δ : ℕ) (ε : ℝ) (hΔ : 2 ≤ Δ) (hε : ε < 1 / 2) :
    deadline C n Δ ε + 1 + deadline K n Δ ε ≤ deadline (C + K + 3) n Δ ε := by
  let T := (Δ : ℝ) ^ ((1 : ℝ) / 2 - ε) + (logStar n : ℝ)
  have hbase : (1 : ℝ) ≤ Δ := by exact_mod_cast (show 1 ≤ Δ by omega)
  have ht : 1 ≤ T := le_add_of_le_of_nonneg
    (Real.one_le_rpow hbase (sub_nonneg.mpr hε.le)) (Nat.cast_nonneg _)
  have ht0 : 0 ≤ T := zero_le_one.trans ht
  have hC := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg C) ht0)
  have hK := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg K) ht0)
  have htop := Nat.le_ceil (((C + K + 3 : ℕ) : ℝ) * T)
  change ⌈(C : ℝ) * T⌉₊ + 1 + ⌈(K : ℝ) * T⌉₊ ≤ ⌈((C + K + 3 : ℕ) : ℝ) * T⌉₊
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast at htop ⊢
  linarith

theorem main : H1 → H2 → H3 → type_of% @OMA.S_e_coloring_sqrt_delta.main := by
  rintro ⟨q, A, C, hq, hA, hC, stage⟩ lists compile
  obtain ⟨B, K, hB, hK, finish⟩ := lists q hq
  obtain ⟨F, hF, sim⟩ := compile A B C q hA hB hq
  have hq' : (2 : ℝ) < q := by exact_mod_cast (show 2 < q by omega)
  have hε : 1 / (q : ℝ) < 1 / 2 := div_lt_div_of_pos_left zero_lt_one zero_lt_two hq'
  refine ⟨F, C + K + 3, 1 / (q : ℝ), hF, by omega,
    div_pos zero_lt_one (zero_lt_two.trans hq'), hε, ?_⟩
  intro n Δ P uid hn hΔ valid deg
  obtain ⟨x, hx, bound, fixed, residual⟩ := stage n Δ P uid hn hΔ valid deg
  obtain ⟨L, hL, combine⟩ := sim n Δ P uid hn hΔ valid deg x hx
  let b := fun i => decide (x i = Δ + 1)
  obtain ⟨y, hy, mem, proper⟩ := finish n Δ P uid b L hn hΔ valid deg
    (fun i hi => residual i (of_decide_eq_true hi))
    (fun i _ => palette_slack Δ (P i) x (L i) (deg i) (hL i))
    (fun i c hc => ((hL i c).mp hc).1)
  have assigned (i) (hi : x i = Δ + 1) :
      y i < Δ + 1 ∧ ∀ j ∈ P i, x j ≠ y i :=
    (hL i _).mp (mem i (decide_eq_true hi))
  let c := fun i => if x i = Δ + 1 then y i else x i
  have small (i) : c i < Δ + 1 := by
    unfold c
    split
    · exact (assigned i ‹_›).1
    · exact lt_of_le_of_ne (bound i) ‹_›
  refine ⟨fun i => ⟨c i, small i⟩, ?_, ?_⟩
  · have out := combine (deadline K n Δ (1 / (q : ℝ))) y (by simpa [b] using hy)
    intro i
    exact answer_persists (out i) (two_deadlines C K n Δ _ hΔ hε)
  · intro i j hj he
    have eq : c i = c j := congrArg Fin.val he
    have hi : i ∈ P j := ((valid.2 i).2.2.2.2 j).mp hj
    by_cases h₁ : x i = Δ + 1 <;> by_cases h₂ : x j = Δ + 1 <;> simp [c, h₁, h₂] at eq
    · exact proper i j hj (decide_eq_true h₁) (decide_eq_true h₂) eq
    · exact (assigned i h₁).2 j hj eq.symm
    · exact (assigned j h₂).2 i hi eq
    · exact fixed i j hj h₁ h₂ eq

end OMA.R_e_coloring_sqrt_delta_R1
