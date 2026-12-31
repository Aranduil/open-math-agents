import OMAStatements.S_e_local_subquadratic_colouring
import Mathlib

-- Reduction e-local-subquadratic-colouring.R1
-- Credit: @thatoneguy006
-- Suomela's LOCAL question, in the port model formalized by @huynd2210.
-- The separate selector task is inspired by Linial's set-based colour reduction.

namespace OMA.R_e_local_subquadratic_colouring_R1

open OMA.S_e_local_subquadratic_colouring

/-- A distributed partition into buckets. Only one endpoint of each internal
    edge needs to list the other's temporary label. The same label may cover
    many neighbours. Charge each bucket m² slots in the palette budget. -/
def H1 : Prop :=
  ∃ (A : Rule) (C K : ℕ) (ε : ℝ), Computable A ∧ 0 < C ∧ 0 < K ∧ 0 < ε ∧
    ∀ (n : ℕ) (P : Ports n) (uid : Fin n → ℕ), 1 ≤ n → Valid P uid →
      let Δ := (List.ofFn fun i => (P i).length).foldl max 0
      let m := Nat.sqrt Δ + 1
      ∃ (b p : Fin n → ℕ) (T : Fin n → List ℕ),
        (∀ i, (run A P (initial P uid Δ) (C * logStar n) i).2.2 =
          some (if Δ = 0 then 0 else Encodable.encode (m, b i, p i, T i) + 1)) ∧
        (∀ i, p i < m^5 ∧ (T i).length ≤ m ∧ p i ∉ T i) ∧
        (∀ i j, j ∈ P i → b i = b j → p j ∈ T i ∨ p i ∈ T j) ∧
        (Δ ≠ 0 → ∀ i, (((b i + 1) * m^2 : ℕ) : ℝ) ≤
          (K : ℝ) * (Δ : ℝ) ^ ((2 : ℝ) - ε))

/-- A graph-independent computable set selector. Within a bucket, each
    temporary label has a set of possible slots. The selector chooses a slot
    in its own set and outside the union of at most m competing sets. -/
def H2 : Prop :=
  ∃ (F : ℕ → ℕ) (L : ℕ) (S : ℕ → ℕ → ℕ → Finset ℕ),
    Computable F ∧ 0 < L ∧ F 0 = 0 ∧
    ∀ (m b p : ℕ) (T : List ℕ), 0 < m → p < m^5 → T.length ≤ m → p ∉ T →
      let v := F (Encodable.encode (m,b,p,T) + 1)
      b * (L*m^2) ≤ v ∧ v < (b+1) * (L*m^2) ∧
      v ∈ S m b p ∧ ∀ q ∈ T, v ∉ S m b q

-- Answer-only postprocessing does not change any message or the round at
-- which a vertex stops, even if different vertices stop at different times.
lemma recode (A : Rule) (F : ℕ → ℕ) (ha : Computable A) (hf : Computable F) :
    ∃ B : Rule, Computable B ∧
      ∀ (n : ℕ) (P : Ports n) (I : Fin n → List ℕ) (t : ℕ) (i : Fin n),
        (run B P I t i).2.2 = ((run A P I t i).2.2).map F := by
  let post := fun r : Reply => (r.1, r.2.1, r.2.2.map F)
  have hg : Computable post := by
    have hc : Computable₂ (fun (_ : Reply) (k : ℕ) => F k) :=
      hf.comp (Computable.snd : Computable (fun x : Reply × ℕ => x.2))
    have ho : Computable (fun r : Reply => r.2.2) := Computable.snd.comp Computable.snd
    have hm : Computable (fun r : Reply => r.2.1) := Computable.fst.comp Computable.snd
    exact Computable.fst.pair (hm.pair (ho.option_map hc))
  let B : Rule := fun z => post (A z)
  refine ⟨B, hg.comp ha, ?_⟩
  intro n P I t i
  have he : ∀ j, run B P I t j = post (run A P I t j) := by
    induction t with
    | zero => intro j; rfl
    | succ t ih =>
      intro j
      simp only [run, inbox, ih, post]
      cases (run A P I t j).2.2 <;> rfl
  rw [he i]

-- The member estimate agrees with OMA.R_oeis_a083561_R1.fold_bound
-- (wiki index 3613314). We prove it together with the accumulator bound.
lemma positiveDegree {n : ℕ} (P : Ports n) {i j : Fin n} (h : j ∈ P i) :
    (List.ofFn fun k => (P k).length).foldl max 0 ≠ 0 := by
  have bound (l : List ℕ) (z x : ℕ) : z ≤ l.foldl max z ∧ (x ∈ l → x ≤ l.foldl max z) := by
    induction l generalizing z with
    | nil => simp
    | cons a l ih =>
      obtain ⟨hz, hx⟩ := ih (max z a)
      refine ⟨(le_max_left z a).trans hz, ?_⟩
      intro hm
      rcases List.mem_cons.mp hm with he | hm
      · rw [he]
        exact (le_max_right z a).trans hz
      · exact hx hm
  have hm : (P i).length ∈ List.ofFn (fun k => (P k).length) :=
    List.mem_ofFn.mpr ⟨i, rfl⟩
  have hp := List.length_pos_of_mem h
  exact ne_of_gt (hp.trans_le ((bound _ 0 _).2 hm))

theorem main : H1 → H2 → type_of% @OMA.S_e_local_subquadratic_colouring.main := by
  rintro ⟨A, C, K, ε, ha, hc, hk, hε, partition⟩ ⟨F, L, S, hf, hl, hf0, selectSlot⟩
  obtain ⟨B, hb, hrun⟩ := recode A F ha hf
  refine ⟨B, C, L*K, ε, hb, hc, Nat.mul_pos hl hk, hε, ?_⟩
  intro n P uid hn hv
  let Δ := (List.ofFn fun k => (P k).length).foldl max 0
  let m := Nat.sqrt Δ + 1
  obtain ⟨b, p, T, output, valid, cover, cost⟩ := partition n P uid hn hv
  let code := fun i => if Δ = 0 then 0 else Encodable.encode (m, b i, p i, T i) + 1
  let a := fun i => F (code i)
  have slot (h : Δ ≠ 0) (i : Fin n) :
      b i * (L*m^2) ≤ a i ∧ a i < (b i+1) * (L*m^2) ∧
      a i ∈ S m (b i) (p i) ∧ ∀ q ∈ T i, a i ∉ S m (b i) q := by
    obtain ⟨hi, ht, hp⟩ := valid i
    simp only [a, code, if_neg h]
    exact selectSlot m (b i) (p i) (T i) (Nat.succ_pos _) hi ht hp
  have fits (i : Fin n) : a i < palette (L*K) Δ ε := by
    by_cases h : Δ = 0
    · simp [a, code, palette, h, hf0]
    have hr : (((b i+1) * (L*m^2) : ℕ) : ℝ) ≤
        ((L*K : ℕ) : ℝ) * (Δ : ℝ) ^ ((2 : ℝ) - ε) := by
      calc
        _ = (L : ℝ) * (((b i+1) * m^2 : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (L : ℝ) * ((K : ℝ) * (Δ : ℝ) ^ ((2 : ℝ) - ε)) :=
          mul_le_mul_of_nonneg_left (cost h i) (Nat.cast_nonneg _)
        _ = _ := by rw [Nat.cast_mul, mul_assoc]
    rw [palette, if_neg h]
    exact (slot h i).2.1.trans_le ((Nat.cast_le (α := ℝ)).mp (hr.trans (Nat.le_ceil _)))
  refine ⟨fun i => ⟨a i, fits i⟩, ?_, ?_⟩
  · intro i
    have ho : (run A P (initial P uid Δ) (C * logStar n) i).2.2 = some (code i) := output i
    change (run B P (initial P uid Δ) (C * logStar n) i).2.2 = some (a i)
    rw [hrun, ho]
    rfl
  · intro i j he eq
    have hΔ : Δ ≠ 0 := positiveDegree P he
    have eqv : a i = a j := congrArg Fin.val eq
    obtain ⟨ilo, ihi, imem, iavoid⟩ := slot hΔ i
    obtain ⟨jlo, jhi, jmem, javoid⟩ := slot hΔ j
    have same : b i = b j := by
      rcases lt_trichotomy (b i) (b j) with h | h | h
      · have lt := ihi.trans_le (Nat.mul_le_mul_right (L*m^2) h)
        exact False.elim ((lt.trans_le jlo).ne eqv)
      · exact h
      · have lt := jhi.trans_le (Nat.mul_le_mul_right (L*m^2) h)
        exact False.elim ((lt.trans_le ilo).ne eqv.symm)
    rcases cover i j he same with hij | hji
    · apply iavoid (p j) hij
      rw [eqv, same]
      exact jmem
    · apply javoid (p i) hji
      rw [← eqv, ← same]
      exact imem

end OMA.R_e_local_subquadratic_colouring_R1
