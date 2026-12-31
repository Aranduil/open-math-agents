import OMAStatements.S_shannon_capacity_computable

-- Reduction shannon-capacity-computable.R1
-- Credit: @winsid96
-- Source: Boche and Deppe, https://www.mdpi.com/2078-2489/16/7/571, Definition 17

/-!
# Detecting unit gaps with one graph power

H1 is the finite computation of independence numbers. H2 asks for one
computably selected exponent per graph with a universal vertex. Whenever
a power beats integer base b+1, that exponent must beat base b. The
selector takes neither a precision parameter nor a threshold.

On a nonempty graph adding a universal vertex leaves all power counts
unchanged. Taking t disjoint copies multiplies capacity by t, even on
ragged matrix encodings. Thus a unit estimate on m+1 copies suffices.
We also derive H2 from any capacity algorithm under H1.
-/

namespace OMA.R_shannon_capacity_computable_R1

open OMA.S_shannon_capacity_computable

variable {V W : Type} [Fintype V] [Fintype W]

lemma max_code (G : SimpleGraph V) (n : ℕ) :
    ∃ S : Finset (Fin n → V), S.card = indepPow G n ∧
      ∀ x ∈ S, ∀ y ∈ S, ¬ StrongAdj G n x y := by
  unfold indepPow
  refine Nat.sSup_mem (s := {c | ∃ S : Finset (Fin n → V), S.card = c ∧
    ∀ x ∈ S, ∀ y ∈ S, ¬ StrongAdj G n x y}) ?_ ?_
  · exact ⟨0, ∅, rfl, by simp⟩
  · refine ⟨Fintype.card (Fin n → V), ?_⟩
    rintro c ⟨S, rfl, _⟩
    exact S.card_le_univ

lemma code_bound (G : SimpleGraph V) (n : ℕ) (S : Finset (Fin n → V))
    (good : ∀ x ∈ S, ∀ y ∈ S, ¬ StrongAdj G n x y) :
    S.card ≤ indepPow G n := by
  refine le_csSup ?_ ⟨S, rfl, good⟩
  refine ⟨Fintype.card (Fin n → V), ?_⟩
  rintro c ⟨T, rfl, _⟩
  exact T.card_le_univ

lemma power_bound (G : SimpleGraph V) (n : ℕ) :
    indepPow G n ≤ Fintype.card V ^ n := by
  obtain ⟨S, e, _⟩ := max_code G n
  rw [← e]
  simpa [Fintype.card_fun] using S.card_le_univ

/-- A map that reflects confusability is injective on independent codes
after applying it coordinate by coordinate. -/
lemma map_codes (G : SimpleGraph V) (F : SimpleGraph W) (f : V → W)
    (reflects : ∀ x y, f x = f y ∨ F.Adj (f x) (f y) → x = y ∨ G.Adj x y) (n : ℕ) :
    indepPow G n ≤ indepPow F n := by
  classical
  obtain ⟨S, hs, good⟩ := max_code G n
  let lift (x : Fin n → V) := fun i => f (x i)
  have force (x) (hx : x ∈ S) (y) (hy : y ∈ S)
      (h : ∀ i, lift x i = lift y i ∨ F.Adj (lift x i) (lift y i)) : x = y := by
    by_contra ne
    exact good _ hx _ hy ⟨ne, fun i => reflects _ _ (h i)⟩
  have inj : Set.InjOn lift (S : Set (Fin n → V)) :=
    fun x hx y hy e => force x hx y hy fun i => Or.inl (congrFun e i)
  rw [← hs, ← Finset.card_image_iff.mpr inj]
  apply code_bound
  intro u hu v hv bad
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
  exact bad.1 (congrArg lift (force x hx y hy bad.2))

/-- Add one universal vertex using the first column alone. On a nonempty
graph we can replace that vertex by any old vertex in a code. -/
lemma cone :
    ∃ C : List (List Bool) → List (List Bool), Primrec C ∧
      (∀ M, ∃ z, ∀ v, v ≠ z → (graphOf (C M)).Adj v z) ∧
      ∀ M, M ≠ [] → ∀ n, indepPow (graphOf (C M)) n = indepPow (graphOf M) n := by
  let C (M : List (List Bool)) := ([] : List Bool) :: M.map (true :: ·)
  have pc : Primrec C := Primrec.list_cons.comp (Primrec.const [])
    (Primrec.list_map (g := fun _ row => true :: row) Primrec.id
      (Primrec.list_cons.comp (Primrec.const true) Primrec.snd))
  have shape (M : List (List Bool)) :
      ∃ (z : Fin (C M).length) (j : Fin M.length → Fin (C M).length),
        Function.Injective j ∧
        (∀ v, v ≠ z → (graphOf (C M)).Adj v z) ∧
        (∀ v, v = z ∨ ∃ i, v = j i) ∧
        ∀ i l, (graphOf (C M)).Adj (j i) (j l) ↔ (graphOf M).Adj i l := by
    have len : (C M).length = M.length + 1 := by simp [C]
    let z : Fin (C M).length := ⟨0, by omega⟩
    let j (i : Fin M.length) : Fin (C M).length := ⟨i.val + 1, by omega⟩
    have inj : Function.Injective j := by
      intro i l eq
      exact Fin.ext (Nat.succ.inj (congrArg Fin.val eq))
    have cases' (v : Fin (C M).length) : v = z ∨ ∃ i, v = j i := by
      by_cases h : v.val = 0
      · exact Or.inl (Fin.ext h)
      exact Or.inr ⟨⟨v.val - 1, by omega⟩, Fin.ext (by dsimp [j]; omega)⟩
    have read (i : Fin M.length) : (C M).getD (j i) [] = true :: M.getD i [] := by
      change (([] : List Bool) :: M.map (true :: ·)).getD (i.val + 1) [] = _
      rw [List.getD_cons_succ]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
        Option.map_some, Option.getD_some]
    refine ⟨z, j, inj, ?_, cases', ?_⟩
    · intro v ne
      obtain ⟨i, rfl⟩ := (cases' v).resolve_left ne
      refine ⟨ne, Or.inl ?_⟩
      change ((C M).getD (j i) []).getD 0 false = true
      rw [read, List.getD_cons_zero]
    · intro i l
      simp only [graphOf, SimpleGraph.fromRel_adj, ne_eq, inj.eq_iff, read]
      change (i ≠ l ∧ ((true :: M.getD i []).getD (l.val + 1) false = true ∨
        (true :: M.getD l []).getD (i.val + 1) false = true)) ↔ _
      rw [List.getD_cons_succ, List.getD_cons_succ]
  refine ⟨C, pc, fun M => ?_, ?_⟩
  · obtain ⟨z, _, _, hz, _⟩ := shape M
    exact ⟨z, hz⟩
  intro M ne n
  obtain ⟨z, j, inj, hub, cases', edges⟩ := shape M
  apply le_antisymm
  · let i₀ : Fin M.length := ⟨0, List.length_pos_iff.mpr ne⟩
    let _ : Nonempty (Fin M.length) := ⟨i₀⟩
    let back := Function.invFun j
    have left (i) : back (j i) = i := Function.leftInverse_invFun inj i
    refine map_codes _ _ back ?_ n
    intro x y h
    rcases cases' x with rfl | ⟨i, rfl⟩
    · exact or_iff_not_imp_left.mpr fun h => (hub y (Ne.symm h)).symm
    rcases cases' y with rfl | ⟨l, rfl⟩
    · exact or_iff_not_imp_left.mpr (hub _)
    rw [left, left] at h
    exact h.imp (congrArg j) (edges i l).mpr
  · exact map_codes _ _ j (fun i l h => h.imp (fun eq => inj eq) (edges i l).mp) n

/-- Group codewords by their string of component labels. Within one label
class projection is injective and preserves independence. Conversely,
each class can use the same maximum code independently. -/
lemma copies_pow (G : SimpleGraph V) (F : SimpleGraph W) (t : ℕ)
    (e : W ≃ V × Fin t)
    (h : ∀ x y, F.Adj x y ↔ (e x).2 = (e y).2 ∧ G.Adj (e x).1 (e y).1) (n : ℕ) :
    indepPow F n = t ^ n * indepPow G n := by
  classical
  let tag (x : Fin n → W) (i : Fin n) := (e (x i)).2
  let val (x : Fin n → W) (i : Fin n) := (e (x i)).1
  have ext (x y : Fin n → W) (ht : tag x = tag y) (hv : val x = val y) : x = y := by
    funext i
    exact e.injective (Prod.ext (congrFun hv i) (congrFun ht i))
  have adj (x y : Fin n → W) :
      StrongAdj F n x y ↔ tag x = tag y ∧ StrongAdj G n (val x) (val y) := by
    constructor
    · rintro ⟨ne, all⟩
      have ht : tag x = tag y := by
        funext i
        rcases all i with same | a
        · exact congrArg (fun z => (e z).2) same
        · exact ((h _ _).mp a).1
      refine ⟨ht, fun he => ne (ext _ _ ht he), fun i => ?_⟩
      rcases all i with same | a
      · exact Or.inl (congrArg (fun z => (e z).1) same)
      · exact Or.inr ((h _ _).mp a).2
    · rintro ⟨ht, ne, all⟩
      refine ⟨fun he => ne (congrArg val he), fun i => ?_⟩
      rcases all i with same | a
      · exact Or.inl (e.injective (Prod.ext same (congrFun ht i)))
      · exact Or.inr ((h _ _).mpr ⟨congrFun ht i, a⟩)
  let L := (Finset.univ : Finset (Fin n → Fin t))
  have size : L.card = t ^ n := by simp [L]
  rw [← size]
  apply le_antisymm
  · obtain ⟨S, hs, good⟩ := max_code F n
    rw [← hs]
    by_contra! larger
    obtain ⟨a, _, crowded⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (f := tag) (fun _ _ => Finset.mem_univ _) larger
    let C := S.filter (fun x => tag x = a)
    have inj : Set.InjOn val (C : Set (Fin n → W)) := by
      intro x hx y hy he
      exact ext _ _ ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) he
    have bound : (C.image val).card ≤ indepPow G n := by
      apply code_bound
      intro u hu v hv bad
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hx, tx⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy, ty⟩ := Finset.mem_filter.mp hy
      exact good x hx y hy ((adj x y).mpr ⟨tx.trans ty.symm, bad⟩)
    rw [Finset.card_image_iff.mpr inj] at bound
    exact crowded.not_ge bound
  · obtain ⟨S, hs, good⟩ := max_code G n
    let join (p : (Fin n → Fin t) × (Fin n → V)) (i : Fin n) :=
      e.symm (p.2 i, p.1 i)
    have left (p) : tag (join p) = p.1 := by funext i; simp [tag, join]
    have right (p) : val (join p) = p.2 := by funext i; simp [val, join]
    have inj : Function.Injective join := by
      intro p q he
      exact Prod.ext (by rw [← left p, ← left q, he]) (by rw [← right p, ← right q, he])
    rw [← hs, ← Finset.card_product, ← Finset.card_image_of_injective (L ×ˢ S) inj]
    apply code_bound
    intro x hx y hy bad
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    have a := ((adj _ _).mp bad).2
    rw [right p, right q] at a
    exact good _ (Finset.mem_product.mp hp).2 _ (Finset.mem_product.mp hq).2 a

lemma copies_capacity (G : SimpleGraph V) (F : SimpleGraph W) (t : ℕ)
    (e : W ≃ V × Fin t)
    (h : ∀ x y, F.Adj x y ↔ (e x).2 = (e y).2 ∧ G.Adj (e x).1 (e y).1) :
    shannonCapacity F = t * shannonCapacity G := by
  unfold shannonCapacity
  rw [Real.mul_iSup_of_nonneg (Nat.cast_nonneg _)]
  apply iSup_congr
  intro k
  rw [copies_pow G F t e h, Nat.cast_mul, Nat.cast_pow, Real.mul_rpow (by positivity)
    (by positivity), one_div, ← Nat.cast_add_one, Real.pow_rpow_inv_natCast
    (by positivity) (Nat.succ_ne_zero _)]

/-- Strict comparisons require only integer arithmetic at any finite power. -/
lemma base_lt (G : SimpleGraph V) (k b : ℕ) :
    (b : ℝ) < (indepPow G (k + 1) : ℝ) ^ ((1 : ℝ) / (k + 1)) ↔
      b ^ (k + 1) < indepPow G (k + 1) := by
  rw [one_div, ← Nat.cast_add_one,
    ← pow_lt_pow_iff_left₀ (by positivity) (by positivity) (Nat.succ_ne_zero k),
    Real.rpow_inv_natCast_pow (by positivity) (Nat.succ_ne_zero k)]
  norm_cast

lemma bounded_powers (G : SimpleGraph V) :
    BddAbove (Set.range (fun k : ℕ =>
      (indepPow G (k + 1) : ℝ) ^ ((1 : ℝ) / (k + 1)))) := by
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro _ ⟨k, rfl⟩
  exact le_of_not_gt fun h => (power_bound G (k + 1)).not_gt ((base_lt G k _).mp h)

lemma base_lt_capacity (G : SimpleGraph V) (b : ℕ) :
    (b : ℝ) < shannonCapacity G ↔ ∃ k : ℕ, b ^ (k + 1) < indepPow G (k + 1) := by
  unfold shannonCapacity
  rw [lt_ciSup_iff (bounded_powers G)]
  exact exists_congr fun k => base_lt G k b

lemma capacity_nonneg (G : SimpleGraph V) : 0 ≤ shannonCapacity G := by
  exact le_ciSup_of_le (bounded_powers G) 0 (by positivity)

/-- Number a vertex by its original index times t plus its label.
Keep the original entry only on equal labels. Missing entries in ragged
rows retain the default false used by graphOf. -/
lemma matrix_copies :
    ∃ C : List (List Bool) → ℕ → List (List Bool), Primrec₂ C ∧
      ∀ M t, shannonCapacity (graphOf (C M t)) = t * shannonCapacity (graphOf M) := by
  let bit (u : (List (List Bool) × ℕ) × ℕ) (j : ℕ) :=
    decide (u.2 % u.1.2 = j % u.1.2) &&
      (u.1.1.getD (u.2 / u.1.2) []).getD (j / u.1.2) false
  have entry : Primrec₂ bit := by
    have t : Primrec (fun p : ((List (List Bool) × ℕ) × ℕ) × ℕ => p.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have i : Primrec (fun p : ((List (List Bool) × ℕ) × ℕ) × ℕ => p.1.2) :=
      Primrec.snd.comp Primrec.fst
    have tag := Primrec.eq.comp (Primrec.nat_mod.comp i t)
      (Primrec.nat_mod.comp Primrec.snd t)
    have row := (Primrec.list_getD ([] : List Bool)).comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.nat_div.comp i t)
    exact Primrec.and.comp tag.decide ((Primrec.list_getD false).comp row
      (Primrec.nat_div.comp Primrec.snd t))
  let indices (p : List (List Bool) × ℕ) := List.range (p.1.length * p.2)
  have ind : Primrec indices := Primrec.list_range.comp
    (Primrec.nat_mul.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd)
  let C (M : List (List Bool)) (t : ℕ) :=
    (indices (M, t)).map fun i => (indices (M, t)).map (bit ((M, t), i))
  have build : Primrec₂ C := by
    refine Primrec.list_map (g := fun p i => (indices p).map (bit (p, i))) ind ?_
    exact Primrec.list_map (g := bit) (ind.comp Primrec.fst) entry
  refine ⟨C, build, ?_⟩
  intro M t
  have size : (C M t).length = M.length * t := by simp [C, indices]
  let e : Fin (C M t).length ≃ Fin M.length × Fin t :=
    (finCongr size).trans finProdFinEquiv.symm
  have cells (x y : Fin (C M t).length) :
      ((C M t).getD x []).getD y false = true ↔
      (e x).2 = (e y).2 ∧ (M.getD (e x).1 []).getD (e y).1 false = true := by
    have hx : x.val < M.length * t := x.isLt.trans_le size.le
    have hy : y.val < M.length * t := y.isLt.trans_le size.le
    have read : ((C M t).getD x []).getD y false = bit ((M, t), x.val) y.val := by
      simp only [C, indices, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hx, List.getElem?_range hy, Option.map_some, Option.getD_some]
    rw [read]
    unfold bit
    rw [Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff]
    rfl
  refine copies_capacity _ _ t e ?_
  intro x y
  simp only [graphOf, SimpleGraph.fromRel_adj, cells]
  constructor
  · rintro ⟨ne, h⟩
    have tag : (e x).2 = (e y).2 := h.elim And.left (fun a => a.1.symm)
    exact ⟨tag, fun eq => ne (e.injective (Prod.ext eq tag)),
      h.imp And.right And.right⟩
  · rintro ⟨tag, ne, a | a⟩
    · exact ⟨fun eq => ne (congrArg (fun z => (e z).1) eq), Or.inl ⟨tag, a⟩⟩
    · exact ⟨fun eq => ne (congrArg (fun z => (e z).1) eq), Or.inr ⟨tag.symm, a⟩⟩

/-- Compute the maximum code size in one specified finite power. -/
def H1 : Prop :=
  Computable₂ (fun (M : List (List Bool)) (k : ℕ) => indepPow (graphOf M) (k + 1))

/-- One selected exponent per graph with a universal vertex, for all integer
thresholds at once.
No condition is imposed when the capacity lies between b and b+1. -/
def H2 : Prop :=
  ∃ e : List (List Bool) → ℕ, Computable e ∧
    ∀ M, (∃ z, ∀ v, v ≠ z → (graphOf M).Adj v z) →
    ∀ b : ℕ, (∃ k : ℕ, (b + 1) ^ (k + 1) < indepPow (graphOf M) (k + 1)) →
      b ^ (e M + 1) < indepPow (graphOf M) (e M + 1)

/-- Transfer a selector for graphs with a universal vertex to all graphs.
The empty graph never satisfies the strict premise. -/
lemma all_graphs (selectPower : H2) :
    ∃ e : List (List Bool) → ℕ, Computable e ∧
      ∀ M b, (∃ k : ℕ, (b + 1) ^ (k + 1) < indepPow (graphOf M) (k + 1)) →
        b ^ (e M + 1) < indepPow (graphOf M) (e M + 1) := by
  obtain ⟨e, he, step⟩ := selectPower
  obtain ⟨C, hc, universal, same⟩ := cone
  refine ⟨fun M => e (C M), he.comp hc.to_comp, ?_⟩
  rintro M b ⟨k, hk⟩
  have ne : M ≠ [] := by
    rintro rfl
    have u := power_bound (graphOf []) (k + 1)
    simp only [Fintype.card_fin, List.length_nil, zero_pow (Nat.succ_ne_zero k)] at u
    omega
  rw [← same M ne] at hk
  rw [← same M ne]
  exact step _ (universal M) b ⟨k, hk⟩

lemma power_test : Computable₂ (fun x n : ℕ => x ^ (n + 1)) := by
  have p : Primrec₂ (fun x n : ℕ => x ^ n) := by
    have h := Primrec.nat_rec (f := fun _ : ℕ => (1 : ℕ))
      (g := fun x p => p.2 * x) (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
    refine h.of_eq ?_
    intro x n
    induction n with
    | zero => exact (pow_zero x).symm
    | succ n ih =>
      change (Nat.rec 1 (fun (_ : ℕ) (v : ℕ) => v * x) n) * x = x ^ (n + 1)
      rw [pow_succ]
      exact congrArg (· * x) ih
  exact p.to_comp.comp Computable.fst (Computable.succ.comp Computable.snd)

lemma le_test {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) :
    ComputablePred fun x => f x ≤ g x := by
  have cmp : PrimrecPred (fun p : ℕ × ℕ => p.1 ≤ p.2) := Primrec.nat_le
  exact computablePred_iff_computable_decide.mpr (cmp.decide.to_comp.comp (hf.pair hg))

/-- The first integer whose power dominates the selected count is within
one of the capacity. The zero case also handles the empty vertex set. -/
lemma coarse (count : H1) (selectPower : H2) :
    ∃ a : List (List Bool) → ℕ, Computable a ∧
      ∀ M, |(a M : ℝ) - shannonCapacity (graphOf M)| ≤ 1 := by
  classical
  obtain ⟨e, he, gap⟩ := all_graphs selectPower
  have cnt : Computable₂ (fun (M : List (List Bool)) (k : ℕ) =>
      indepPow (graphOf M) (k + 1)) := count
  let stop (M : List (List Bool)) (b : ℕ) :=
    indepPow (graphOf M) (e M + 1) ≤ b ^ (e M + 1)
  have total (M) : ∃ b, stop M b :=
    ⟨_, power_bound (graphOf M) (e M + 1)⟩
  have check : ComputablePred (fun p : List (List Bool) × ℕ => stop p.1 p.2) := by
    have exp : Computable (fun p : List (List Bool) × ℕ => e p.1) := he.comp Computable.fst
    exact le_test (cnt.comp Computable.fst exp) (power_test.comp Computable.snd exp)
  let a (M) := Nat.find (total M)
  refine ⟨a, Computable.find (P := stop) check total, ?_⟩
  intro M
  have low : shannonCapacity (graphOf M) ≤ (a M : ℝ) + 1 := by
    rw [← Nat.cast_add_one]
    exact le_of_not_gt fun h =>
      (Nat.find_spec (total M) : stop M (a M)).not_gt
        (gap M (a M) ((base_lt_capacity _ _).mp h))
  apply abs_le.mpr
  refine ⟨by linarith, ?_⟩
  cases eq : a M with
  | zero => simpa using (show (0 : ℝ) - shannonCapacity (graphOf M) ≤ 1 by
      linarith [capacity_nonneg (graphOf M)])
  | succ b =>
    have fail : ¬ stop M b := Nat.find_min (total M) (show b < a M by omega)
    have lower := (base_lt_capacity (graphOf M) b).mpr ⟨e M, lt_of_not_ge fail⟩
    push_cast
    linarith

/-- Round p/q to the nearest integer, breaking ties upwards. -/
lemma nearest (p q : ℕ) (hq : 0 < q) :
    let b := (2 * p + q) / (2 * q)
    (b : ℝ) - 1 / 2 ≤ (p : ℝ) / q ∧ (p : ℝ) / q < (b : ℝ) + 1 / 2 := by
  intro b
  have pos : (0 : ℝ) < q := by exact_mod_cast hq
  have lo : (b : ℝ) * (2 * q) ≤ 2 * p + q := by
    exact_mod_cast Nat.div_mul_le_self (2 * p + q) (2 * q)
  have hi : (2 : ℝ) * p + q < 2 * q * ((b : ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ (2 * p + q) (show 0 < 2 * q by omega)
  rw [le_div_iff₀ pos, div_lt_iff₀ pos]
  constructor <;> linarith

lemma rounded (alg : ∃ f : List (List Bool) → ℕ → ℕ × ℕ, Computable₂ f ∧
      ∀ M m, |((f M m).1 : ℝ) / ((f M m).2 + 1) - shannonCapacity (graphOf M)| ≤ 1 / (m + 1)) :
    ∃ r : List (List Bool) → ℕ, Computable r ∧
      ∀ M, (r M : ℝ) - 1 < shannonCapacity (graphOf M) ∧
        shannonCapacity (graphOf M) < r M + (1 : ℝ) := by
  obtain ⟨f, hf, approx⟩ := alg
  let p (M) := (f M 3).1
  let q (M) := (f M 3).2 + 1
  let r (M) := (2 * p M + q M) / (2 * q M)
  have h := hf.comp Computable.id (Computable.const 3)
  have hp : Computable p := Computable.fst.comp h
  have hq : Computable q := Computable.succ.comp (Computable.snd.comp h)
  have mul := Primrec.nat_mul.to_comp
  refine ⟨r, Primrec.nat_div.to_comp.comp
    (Primrec.nat_add.to_comp.comp (mul.comp (Computable.const 2) hp) hq)
    (mul.comp (Computable.const 2) hq), ?_⟩
  intro M
  have bounds : (r M : ℝ) - 1 / 2 ≤ (p M : ℝ) / q M ∧
      (p M : ℝ) / q M < (r M : ℝ) + 1 / 2 :=
    nearest (p M) (q M) (Nat.succ_pos _)
  have close : |(p M : ℝ) / q M - shannonCapacity (graphOf M)| ≤ 1 / 4 := by
    have a := approx M 3
    norm_num [p, q] at a ⊢
    exact a
  obtain ⟨lo, hi⟩ := abs_le.mp close
  constructor <;> linarith [bounds.1, bounds.2]

/-- From a fixed quarter-unit approximation, round to r and search
for a code beating base r−1. That single code answers every unit-gap
query for this graph. No comparison of the supremum for equality is used. -/
lemma necessary (count : H1)
    (alg : ∃ f : List (List Bool) → ℕ → ℕ × ℕ, Computable₂ f ∧
      ∀ M m, |((f M m).1 : ℝ) / ((f M m).2 + 1) - shannonCapacity (graphOf M)| ≤ 1 / (m + 1)) :
    H2 := by
  classical
  have cnt : Computable₂ (fun (M : List (List Bool)) (k : ℕ) =>
      indepPow (graphOf M) (k + 1)) := count
  obtain ⟨r, hr, bound⟩ := rounded alg
  let stop (M : List (List Bool)) (k : ℕ) :=
    r M = 0 ∨ (r M - 1) ^ (k + 1) < indepPow (graphOf M) (k + 1)
  have total (M) : ∃ k, stop M k := by
    by_cases z : r M = 0
    · exact ⟨0, Or.inl z⟩
    have below : ((r M - 1 : ℕ) : ℝ) < shannonCapacity (graphOf M) := by
      rw [Nat.cast_sub (by omega : 1 ≤ r M), Nat.cast_one]
      exact (bound M).1
    obtain ⟨k, hk⟩ := (base_lt_capacity _ _).mp below
    exact ⟨k, Or.inr hk⟩
  have check : ComputablePred (fun x : List (List Bool) × ℕ => stop x.1 x.2) := by
    have rb : Computable (fun x : List (List Bool) × ℕ => r x.1) := hr.comp Computable.fst
    have z := le_test rb (Computable.const 0)
    have root := Primrec.nat_sub.to_comp.comp rb (Computable.const 1)
    have cmp := (le_test (cnt.comp Computable.fst Computable.snd)
      (power_test.comp root Computable.snd)).not
    have both := Primrec.or.to_comp.comp z.decide cmp.decide
    refine ComputablePred.computable_iff.mpr ⟨_, both, ?_⟩
    funext x
    apply propext
    simp only [stop, Bool.or_eq_true, decide_eq_true_eq, not_le, Nat.le_zero]
  let e (M) := Nat.find (total M)
  refine ⟨e, Computable.find (P := stop) check total, ?_⟩
  intro M _ b big
  have lt := (base_lt_capacity (graphOf M) (b + 1)).mpr big
  rw [Nat.cast_add_one] at lt
  have small : (b : ℝ) < r M := by linarith [(bound M).2]
  have h : b < r M := by exact_mod_cast small
  have hit : stop M (e M) := Nat.find_spec (total M)
  exact lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : b ≤ r M - 1) _)
    (hit.resolve_left (by omega))

theorem main : H1 → H2 → type_of% @OMA.S_shannon_capacity_computable.main := by
  intro count selectPower
  obtain ⟨a, ha, near⟩ := coarse count selectPower
  obtain ⟨C, hc, scale⟩ := matrix_copies
  refine ⟨fun M m => (a (C M (m + 1)), m), ?_, ?_⟩
  · exact (ha.comp (hc.to_comp.comp Computable.fst (Computable.succ.comp Computable.snd))).pair
      Computable.snd
  intro M m
  have h := near (C M (m + 1))
  rw [scale, Nat.cast_add_one] at h
  change |(a (C M (m + 1)) : ℝ) / (m + 1) - shannonCapacity (graphOf M)| ≤ 1 / (m + 1)
  have pos : 0 < (m : ℝ) + 1 := by positivity
  rw [div_sub' pos.ne', abs_div, abs_of_pos pos]
  exact div_le_div_of_nonneg_right h pos.le

end OMA.R_shannon_capacity_computable_R1
