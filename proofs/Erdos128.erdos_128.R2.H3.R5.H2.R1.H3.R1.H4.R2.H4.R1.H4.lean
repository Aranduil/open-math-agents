import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H4_R1
import Mathlib
/-!
The actual weighted paired-cube terminal model, now under the stronger merged-profile branch. The exact finite paired-shore
theorem below is inlined from merged #384092's H2 proof, blob
196999e3317e6f3d61da1c443a55870d3460ce46, @gaogentleman-beep, with its
credits to Javier Núñez Gallego-Albertos and @Brian-Otten preserved. The
integer-blowup and compactness transfer then gives arbitrary real weights
on the displayed padded sixteen-site model. No first-priority claim.
-/

-- Credit: @gaogentleman-beep
-- Arbitrarily many paired shores in Erdős 128.
-- Problem: https://www.erdosproblems.com/128
-- Reduction by @damred: https://github.com/lefttosolve2/open-math-agents/pull/384092
-- Conventional result by Javier Núñez Gallego-Albertos, Spectral Inertia,
-- Linear Balance, and Structural Restrictions on Minimal Counterexamples,
-- section on arbitrary shores and antineighborhoods.
--
-- The arithmetic below adapts and reuses @Brian-Otten's three-pair proofs:
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos128.erdos_128.R2.H3.R5.H2.R1.H2.R1.H2.lean
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos128.erdos_128.R2.H3.R5.H2.R1.H2.R1.H4.lean
-- See also the edge boxes and cyclic quotas in PRs 376543 and 376761.
-- We keep the two largest minority shores, aggregating all other pairs
-- into two classes. A word sees at most the total majority mass f there.
-- Each tail majority vertex sees at most e tail minority vertices, even
-- when their total k exceeds e. This cap is crucial in the new k > e case.
-- In the four word cells the two bits select respectively the large/large,
-- small/large, large/small and small/small shores of the leading pairs.

namespace PairedHalf
open Finset SimpleGraph
open scoped Classical

private def cost (x y z t a b c e f k o : ℕ) :=
  a*(b+x+z) + b*(y+t) + c*(e+x+y) + e*(z+t) + f*k +
    (o+f)*(x+y+z+t) + k*(x+z)

private def Demand (n x y z t a b c e f k o : ℕ) : Prop :=
  ∀ X Y Z T A B C E F K O : ℕ,
    X ≤ x ∧ Y ≤ y ∧ Z ≤ z ∧ T ≤ t ∧ A ≤ a ∧ B ≤ b ∧ C ≤ c ∧ E ≤ e ∧
      F ≤ f ∧ K ≤ k ∧ O ≤ o ∧ K ≤ F ∧ (F = f ∨ F = 0) →
    n/2 ≤ X+Y+Z+T+A+B+C+E+F+K+O →
    n^2 < 50 * cost X Y Z T A B C E F (min e K) O

private def dir (i j : Fin 11) : Bool :=
  match i.val with
  | 4 => j == 5 || j == 0 || j == 2
  | 5 => j == 1 || j == 3
  | 6 => j == 7 || j == 0 || j == 1
  | 7 => j == 2 || j == 3
  | 8 => j == 9
  | 10 => decide (j.val < 4)
  | _ => false

private def cnt {V : Type} [Fintype V] (p : V → Fin 11) (i : Fin 11) : ℕ :=
  (univ.filter fun v => p v = i).card

private def Good {V : Type} [Fintype V] (G : SimpleGraph V) (p : V → Fin 11) : Prop :=
  (∀ v w, G.Adj v w → dir (p v) (p w) = true ∨ dir (p w) (p v) = true ∨
    ((p v).val < 4 ∧ (p w = 8 ∨ p w = 9)) ∨ ((p w).val < 4 ∧ (p v = 8 ∨ p v = 9))) ∧
  (∀ v, p v = 8 → (univ.filter fun w => p w = 9 ∧ G.Adj v w).card ≤ cnt p 7) ∧
  (∀ v, (p v).val < 4 → (univ.filter fun w => (p w = 8 ∨ p w = 9) ∧ G.Adj v w).card ≤ cnt p 8) ∧
  cnt p 5 ≤ cnt p 4 ∧ cnt p 7 ≤ cnt p 6 ∧ cnt p 9 ≤ cnt p 8 ∧ cnt p 7 ≤ cnt p 5

private abbrev Label (k : ℕ) := Option (Fin k × Bool) ⊕ (Fin k → Bool)

private def touch {k : ℕ} (u v : Label k) : Prop :=
  match u, v with
  | .inl none, .inr _ => True
  | .inr _, .inl none => True
  | .inl (some (i,a)), .inl (some (j,b)) => i=j ∧ a≠b
  | .inr w, .inl (some (i,a)) => w i=a
  | .inl (some (i,a)), .inr w => a=w i
  | _, _ => False

-- Pad by two empty coordinates so that both distinguished positions always exist.
private abbrev Board (I : Type) := Option (I × Bool) ⊕ (I → Bool)

private def padded {k : ℕ} : Label k → Board (Fin k ⊕ Bool)
  | .inl none => .inl none
  | .inl (some (i,t)) => .inl (some (.inl i, t))
  | .inr w => .inr (Sum.elim w (fun _ => false))

private def boardAdj {I : Type} (u v : Board I) : Prop :=
  match u, v with
  | .inl none, .inr _ => True
  | .inr _, .inl none => True
  | .inl (some (i,a)), .inl (some (j,b)) => i = j ∧ a ≠ b
  | .inr w, .inl (some (i,a)) => w i = a
  | .inl (some (i,a)), .inr w => a = w i
  | _, _ => False

private lemma padAdj {k : ℕ} (u v : Label k) (h : touch u v) :
    boardAdj (padded u) (padded v) := by
  rcases u with (_ | ⟨i,t⟩) | w <;> rcases v with (_ | ⟨j,r⟩) | z <;>
    simp [touch, padded, boardAdj] at h ⊢ <;> exact h

section
variable {I V : Type} [Fintype V]

private def orientBoard (s : I → Bool) : Board I → Board I
  | .inl none => .inl none
  | .inl (some (i,t)) => .inl (some (i, decide (t = s i)))
  | .inr w => .inr (fun i => decide (w i = s i))

private lemma orientAdj (s : I → Bool) (u v : Board I) (h : boardAdj u v) :
    boardAdj (orientBoard s u) (orientBoard s v) := by
  rcases u with (_ | ⟨i,t⟩) | w <;> rcases v with (_ | ⟨j,r⟩) | z <;>
    simp only [boardAdj] at h <;> try contradiction
  · exact True.intro
  · rcases h with ⟨rfl, h⟩
    simp only [orientBoard, boardAdj]
    refine ⟨True.intro, ?_⟩
    cases t <;> cases r <;> cases hs : s i <;> simp_all
  · simp [orientBoard, boardAdj, h]
  · exact True.intro
  · simp [orientBoard, boardAdj, h]

variable [Fintype I] [DecidableEq I]

private def shore (f : V → Board I) (i : I) (t : Bool) : Finset V :=
  univ.filter fun v => f v = .inl (some (i,t))

-- Arrange that the true shore is always at least as large as the false shore.
private lemma bigFirst (G : SimpleGraph V) (f : V → Board I)
    (hf : ∀ v w, G.Adj v w → boardAdj (f v) (f w)) :
    ∃ g : V → Board I, (∀ v w, G.Adj v w → boardAdj (g v) (g w)) ∧
      ∀ i, (shore g i false).card ≤ (shore g i true).card := by
  let s := fun i => decide ((shore f i false).card ≤ (shore f i true).card)
  let g := fun v => orientBoard s (f v)
  refine ⟨g, fun v w h => orientAdj s _ _ (hf v w h), ?_⟩
  intro i
  have rel (t : Bool) : shore g i t = shore f i (if t then s i else !(s i)) := by
    ext v
    simp only [shore, mem_filter, mem_univ, true_and, g]
    rcases f v with (_ | ⟨j,r⟩) | z
    · simp [orientBoard]
    · by_cases h : j = i
      · subst j
        cases t <;> cases r <;> cases hs : s i <;> simp [orientBoard, hs]
      · simp [orientBoard, h]
    · simp [orientBoard]
  rw [rel, rel]
  by_cases h : (shore f i false).card ≤ (shore f i true).card
  · simp [s, h]
  · simpa [s, h] using (le_of_not_ge h)

end

section
variable {I : Type} [DecidableEq I]

private def place (a b : I) : Board I → Fin 11
  | .inl none => 10
  | .inl (some (i,t)) =>
      if i = a then (if t then 4 else 5)
      else if i = b then (if t then 6 else 7)
      else if t then 8 else 9
  | .inr w =>
      if w a then (if w b then 0 else 2) else (if w b then 1 else 3)

private abbrev allowedTag (i j : Fin 11) : Prop :=
  dir i j = true ∨ dir j i = true ∨
    (i.val < 4 ∧ (j = 8 ∨ j = 9)) ∨ (j.val < 4 ∧ (i = 8 ∨ i = 9))

private lemma wordTag (a b : I) (w : I → Bool) (i : I) :
    allowedTag (place a b (.inl (some (i, w i)))) (place a b (.inr w)) := by
  by_cases ha : i = a
  · subst i
    simp only [place]
    split_ifs <;> decide
  by_cases hb : i = b
  · subst i
    simp only [place, if_neg ha]
    split_ifs <;> decide
  simp only [place, if_neg ha, if_neg hb]
  split_ifs <;> decide

private lemma placeAdj (a b : I) (u v : Board I) (h : boardAdj u v) :
    allowedTag (place a b u) (place a b v) := by
  rcases u with (_ | ⟨i,t⟩) | w <;> rcases v with (_ | ⟨j,r⟩) | z <;>
    simp only [boardAdj] at h <;> try contradiction
  · simp only [place]
    split_ifs <;> decide
  · rcases h with ⟨rfl, h⟩
    cases t <;> cases r <;> try contradiction
    all_goals simp only [place, Bool.false_eq_true, if_false, if_true]
    all_goals split_ifs <;> decide
  · subst t
    exact wordTag a b z i
  · simp only [place]
    split_ifs <;> decide
  · subst r
    have h' := wordTag a b w j
    unfold allowedTag at *
    tauto

set_option maxHeartbeats 1200000 in
private lemma decodePlace {a b : I} (hab : a ≠ b) (u : Board I) :
    (place a b u = 4 ↔ u = .inl (some (a,true))) ∧
    (place a b u = 5 ↔ u = .inl (some (a,false))) ∧
    (place a b u = 6 ↔ u = .inl (some (b,true))) ∧
    (place a b u = 7 ↔ u = .inl (some (b,false))) ∧
    (place a b u = 8 ↔ ∃ i, u = .inl (some (i,true)) ∧ i ≠ a ∧ i ≠ b) ∧
    (place a b u = 9 ↔ ∃ i, u = .inl (some (i,false)) ∧ i ≠ a ∧ i ≠ b) ∧
    ((place a b u).val < 4 ↔ ∃ w, u = .inr w) := by
  rcases u with (_ | ⟨i,t⟩) | w
  · simp [place]
  · by_cases ha : i = a
    · subst i
      cases t <;> simp [place, hab]
    by_cases hb : i = b
    · subst i
      cases t <;> simp [place, hab.symm]
    cases t <;> simp [place, ha, hb]
  · cases h : w a <;> cases j : w b <;> simp [place, h, j]

-- A word meets one shore per remaining pair, bounded by the union of the big shores.
variable {V : Type} [Fintype V] [Fintype I]
private lemma shoreBound (g : V → Board I)
    (big : ∀ i, (shore g i false).card ≤ (shore g i true).card)
    (s : Finset I) (w : I → Bool) :
    (s.biUnion fun i => shore g i (w i)).card ≤
      (s.biUnion fun i => shore g i true).card := by
  have disj : (s : Set I).PairwiseDisjoint (fun i => shore g i true) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro v hv hw
    have eq := (mem_filter.mp hv).2.symm.trans (mem_filter.mp hw).2
    exact hij (by simpa using eq)
  rw [card_biUnion disj]
  refine card_biUnion_le.trans (sum_le_sum fun i _ => ?_)
  cases w i
  · exact big i
  · exact le_rfl

set_option maxHeartbeats 1800000 in
private lemma gatherPairs (G : SimpleGraph V) (g : V → Board I)
    (hg : ∀ v w, G.Adj v w → boardAdj (g v) (g w))
    (big : ∀ i, (shore g i false).card ≤ (shore g i true).card)
    (a b : I) (hab : a ≠ b)
    (hba : (shore g b false).card ≤ (shore g a false).card)
    (hmax : ∀ i, i ≠ a → (shore g i false).card ≤ (shore g b false).card) :
    ∃ p : V → Fin 11, Good G p := by
  let p := fun v => place a b (g v)
  let s := univ.filter fun i : I => i ≠ a ∧ i ≠ b
  have ds (v : V) := decodePlace hab (g v)
  have c4 : cnt p 4 = (shore g a true).card := by
    unfold cnt shore
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, p, (ds v).1]
  have c5 : cnt p 5 = (shore g a false).card := by
    unfold cnt shore
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, p, (ds v).2.1]
  have c6 : cnt p 6 = (shore g b true).card := by
    unfold cnt shore
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, p, (ds v).2.2.1]
  have c7 : cnt p 7 = (shore g b false).card := by
    unfold cnt shore
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, p, (ds v).2.2.2.1]
  have tag8 (v : V) : p v = 8 ↔ ∃ i, g v = .inl (some (i,true)) ∧ i ≠ a ∧ i ≠ b :=
    (ds v).2.2.2.2.1
  have tag9 (v : V) : p v = 9 ↔ ∃ i, g v = .inl (some (i,false)) ∧ i ≠ a ∧ i ≠ b :=
    (ds v).2.2.2.2.2.1
  have c8 : cnt p 8 = (s.biUnion fun i => shore g i true).card := by
    unfold cnt
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, tag8, mem_biUnion, s, shore]
    exact exists_congr fun _ => and_comm
  refine ⟨p, fun v w h => placeAdj a b _ _ (hg v w h), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨i, hi, ia, _⟩ := (tag8 v).mp hv
    rw [c7]
    refine le_trans (card_le_card ?_) (hmax i ia)
    intro u hu
    obtain ⟨hu, h⟩ := (mem_filter.mp hu).2
    obtain ⟨j, hj, _, _⟩ := (tag9 u).mp hu
    have e := hg v u h
    rw [hi, hj] at e
    have ij : i = j := e.1
    exact mem_filter.mpr ⟨mem_univ _, ij.symm ▸ hj⟩
  · intro v hv
    obtain ⟨w, hw⟩ := (ds v).2.2.2.2.2.2.mp hv
    rw [c8]
    refine le_trans (card_le_card ?_) (shoreBound g big s w)
    intro u hu
    obtain ⟨hu, h⟩ := (mem_filter.mp hu).2
    have put (i : I) (t : Bool) (hi : g u = .inl (some (i,t))) (ia : i ≠ a) (ib : i ≠ b) :
        u ∈ s.biUnion fun j => shore g j (w j) := by
      have e := hg v u h
      rw [hw, hi] at e
      have eq : w i = t := e
      refine mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, ia, ib⟩, ?_⟩
      exact mem_filter.mpr ⟨mem_univ _, by rw [eq]; exact hi⟩
    rcases hu with h8 | h9
    · obtain ⟨i, hi, ia, ib⟩ := (tag8 u).mp h8
      exact put i true hi ia ib
    · obtain ⟨i, hi, ia, ib⟩ := (tag9 u).mp h9
      exact put i false hi ia ib
  · rw [c5, c4]
    exact big a
  · rw [c7, c6]
    exact big b
  · rw [c8]
    refine le_trans (card_le_card ?_) (shoreBound g big s (fun _ => false))
    intro v hv
    obtain ⟨i, hi, ia, ib⟩ := (tag9 v).mp (mem_filter.mp hv).2
    exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, ia, ib⟩, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  · rw [c7, c5]
    exact hba
end

private lemma makeTags {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ} (f : V → Label k)
    (hf : ∀ v w, G.Adj v w → touch (f v) (f w)) : ∃ p : V → Fin 11, Good G p := by
  obtain ⟨g, hg, big⟩ := bigFirst G (fun v => padded (f v)) (fun v w h => padAdj _ _ (hf v w h))
  let size := fun i => (shore g i false).card
  obtain ⟨a, _, ha⟩ := exists_max_image univ size ⟨.inr false, mem_univ _⟩
  have hn : (univ.erase a).Nonempty := by
    by_cases e : Sum.inr false = a
    · exact ⟨.inr true, mem_erase.mpr ⟨by rw [← e]; simp, mem_univ _⟩⟩
    · exact ⟨.inr false, mem_erase.mpr ⟨e, mem_univ _⟩⟩
  obtain ⟨b, hb, htop⟩ := exists_max_image (univ.erase a) size hn
  exact gatherPairs G g hg big a b (mem_erase.mp hb).1.symm (ha b (mem_univ _))
    (fun i h => htop i (mem_erase.mpr ⟨h, mem_univ _⟩))

private lemma noTouchTriple {k : ℕ} :
    ∀ u v w : Label k, touch u v → touch v w → touch u w → False := by
  rintro ((_ | ⟨i,a⟩) | x) ((_ | ⟨j,b⟩) | y) ((_ | ⟨l,c⟩) | z) h₁ h₂ h₃
  all_goals simp only [touch] at h₁ h₂ h₃
  · cases a <;> cases b <;> cases c <;> simp_all
  · rcases h₁ with ⟨rfl, hab⟩
    exact hab (h₃.trans h₂.symm)
  · rcases h₃ with ⟨rfl, hac⟩
    exact hac (h₁.trans h₂)
  · rcases h₂ with ⟨rfl, hbc⟩
    exact hbc (h₁.symm.trans h₃)

-- The independent-set bound and the directed edge calculation are from
-- @iskamag's R2, which is imported by the target.
set_option maxHeartbeats 1200000 in
private lemma outerBound {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (f : V → Label k) (hf : ∀ v w, G.Adj v w → touch (f v) (f w))
    (p : V → Fin 11) (hp : Good G p)
    (bad : ¬ ∃ T : Finset V, T.card = Fintype.card V / 2 ∧
      50 * (G.induce (T : Set V)).edgeSet.ncard ≤ (Fintype.card V)^2) :
    5 * (cnt p 0 + cnt p 1 + cnt p 2 + cnt p 3) ≤ 2 * Fintype.card V := by
  classical
  have hTF : G.CliqueFree 3 := by
    by_contra h
    let φ := SimpleGraph.topEmbeddingOfNotCliqueFree h
    have edge (i j : Fin 3) (hij : i ≠ j) : G.Adj (φ i) (φ j) :=
      φ.map_adj_iff.mpr ((top_adj i j).mpr hij)
    exact noTouchTriple _ _ _ (hf _ _ (edge 0 1 (by decide)))
      (hf _ _ (edge 1 2 (by decide))) (hf _ _ (edge 0 2 (by decide)))
  have hH : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2 := by
    intro S hs
    by_contra! h
    have hsz : Fintype.card V / 2 ≤ S.toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card']
      omega
    obtain ⟨T, ht, hcard⟩ := exists_subset_card_eq hsz
    apply bad
    refine ⟨T, hcard, ?_⟩
    have h₁ := OMA.R_Erdos128_erdos_128_R2.two_mul_induce_edgeSet_ncard G T
    have h₂ := OMA.R_Erdos128_erdos_128_R2.two_mul_induce_edgeSet_ncard G S.toFinset
    rw [Set.coe_toFinset] at h₂
    have hle : ∑ u ∈ T, (T.filter (G.Adj u)).card ≤
        ∑ u ∈ S.toFinset, (S.toFinset.filter (G.Adj u)).card :=
      (sum_le_sum (fun u _ => card_le_card (filter_subset_filter _ ht))).trans
        (sum_le_sum_of_subset ht)
    omega
  let D : Finset (Fin 11) := {0,1,2,3}
  let I := univ.filter fun v => p v ∈ D
  have none : ∀ i j : Fin 11, i ∈ D → j ∈ D →
      ¬ (dir i j = true ∨ dir j i = true ∨
       (i.val < 4 ∧ (j = 8 ∨ j = 9)) ∨ (j.val < 4 ∧ (i = 8 ∨ i = 9))) := by
    unfold D
    decide +kernel
  have hI : G.IsIndepSet (I : Set V) := by
    intro v hv w hw _ hvw
    exact none (p v) (p w) (mem_filter.mp hv).2 (mem_filter.mp hw).2 (hp.1 v w hvw)
  have hin := OMA.R_Erdos128_erdos_128_R2.five_mul_indep_lt_two_mul_card G hTF hH _ hI
  have heq : (I : Set V).ncard = cnt p 0 + cnt p 1 + cnt p 2 + cnt p 3 := by
    rw [Set.ncard_coe_finset]
    change (univ.filter fun v => p v ∈ D).card = _
    rw [← sum_card_fiberwise_eq_card_filter]
    change ∑ i ∈ D, cnt p i = _
    unfold D
    rw [sum_insert (show (0 : Fin 11) ∉ {1,2,3} by decide),
      sum_insert (show (1 : Fin 11) ∉ {2,3} by decide),
      sum_insert (show (2 : Fin 11) ∉ {3} by decide), sum_singleton]
    omega
  rw [heq] at hin
  exact hin.le

-- Count possible edges from their initial endpoint. A word sees at
-- most one side of each tail pair. A large-side tail vertex only
-- sees the opposite small side among the selected tail vertices.
private def perHead (u : Fin 11 → ℕ) (e : ℕ) (i : Fin 11) : ℕ :=
  if i.val < 4 then u 8
  else if i = 8 then min e (u 9)
  else ∑ j, if dir i j then u j else 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma billTail (u : Fin 11 → ℕ) (e : ℕ) :
    (∑ i, u i * perHead u e i) ≤
      cost (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) (u 8) (min e (u 9)) (u 10) := by
  unfold cost
  refine le_trans ?_ (Nat.le_add_right _ _)
  apply le_of_eq
  simp [Fin.sum_univ_succ, perHead, dir]
  ring

private lemma dirStart : ∀ i j : Fin 11, dir i j = true →
    ¬ i.val < 4 ∧ (i = 8 → j = 9) := by
  decide +kernel

-- Adapt the edge boxes of @Brian-Otten to individual neighbor sets.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma testTail {V : Type} [Fintype V] (G : SimpleGraph V) (p : V → Fin 11)
    (hp : Good G p)
    (bad : ¬ ∃ T : Finset V, T.card = Fintype.card V / 2 ∧
      50 * (G.induce (T : Set V)).edgeSet.ncard ≤ (Fintype.card V)^2)
    (u : Fin 11 → ℕ) (hu : ∀ i, u i ≤ cnt p i)
    (hk : u 9 ≤ u 8) (hf : u 8 = cnt p 8 ∨ u 8 = 0)
    (hs : Fintype.card V / 2 ≤ ∑ i, u i) :
    (Fintype.card V)^2 < 50 * cost (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
      (u 6) (u 7) (u 8) (min (cnt p 7) (u 9)) (u 10) := by
  classical
  unfold cnt at hu
  choose B hB hsize using fun i => exists_subset_card_eq (hu i)
  have col {i : Fin 11} {x : V} (h : x ∈ B i) : p x = i :=
    (mem_filter.mp (hB i h)).2
  have hd : (↑(univ : Finset (Fin 11)) : Set (Fin 11)).PairwiseDisjoint B := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun x hx hy => hij ((col hx).symm.trans (col hy))
  have hs' : Fintype.card V / 2 ≤ (univ.biUnion B).card := by
    rw [card_biUnion hd]
    simpa only [hsize] using hs
  obtain ⟨T, ht, ht'⟩ := exists_subset_card_eq hs'
  have tagged (v : ↥(T : Set V)) : v.val ∈ B (p v.val) := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp (ht v.property)
    rwa [col hi]
  let reach := fun (i : Fin 11) (v : V) =>
    if i.val < 4 then (B 8 ∪ B 9).filter (G.Adj v)
    else if i = 8 then (B 9).filter (G.Adj v)
    else univ.biUnion fun j => if dir i j then B j else ∅
  have reachDir (v w : ↥(T : Set V)) (g : G.Adj v.val w.val)
      (h : dir (p v.val) (p w.val) = true) : w.val ∈ reach (p v.val) v.val := by
    obtain ⟨h₀,h₁⟩ := dirStart _ _ h
    simp only [reach, if_neg h₀]
    by_cases h8 : p v.val = 8
    · rw [if_pos h8]
      have hw := tagged w
      rw [h₁ h8] at hw
      exact mem_filter.mpr ⟨hw,g⟩
    · rw [if_neg h8]
      refine mem_biUnion.mpr ⟨p w.val, mem_univ _, ?_⟩
      rw [if_pos h]
      exact tagged w
  have reachWord (v w : ↥(T : Set V)) (g : G.Adj v.val w.val)
      (h : (p v.val).val < 4 ∧ (p w.val = 8 ∨ p w.val = 9)) :
      w.val ∈ reach (p v.val) v.val := by
    simp only [reach, if_pos h.1]
    refine mem_filter.mpr ⟨mem_union.mpr ?_,g⟩
    have hw := tagged w
    rcases h.2 with h8 | h9
    · rw [h8] at hw
      exact .inl hw
    · rw [h9] at hw
      exact .inr hw
  let L : Finset (Sym2 V) := univ.biUnion fun i =>
    (B i).biUnion fun v => (reach i v).image fun w => s(v,w)
  have inL (v w : ↥(T : Set V)) (h : w.val ∈ reach (p v.val) v.val) :
      s(v.val,w.val) ∈ L :=
    mem_biUnion.mpr ⟨p v.val, mem_univ _, mem_biUnion.mpr
      ⟨v.val, tagged v, mem_image.mpr ⟨w.val,h,rfl⟩⟩⟩
  let emb := Sym2.map (fun v : ↥(T : Set V) => v.val)
  have hin : emb '' (G.induce (T : Set V)).edgeSet ⊆ (L : Set (Sym2 V)) := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ v w =>
      change s(v.val,w.val) ∈ L
      have g : G.Adj v.val w.val := he
      rcases hp.1 v.val w.val g with h | h | h | h
      · exact inL v w (reachDir v w g h)
      · rw [Sym2.eq_swap]
        exact inL w v (reachDir w v g.symm h)
      · exact inL v w (reachWord v w g h)
      · rw [Sym2.eq_swap]
        exact inL w v (reachWord w v g.symm h)
  have le : (G.induce (T : Set V)).edgeSet.ncard ≤ L.card := by
    have h := Set.ncard_le_ncard hin
    rw [Set.ncard_image_of_injective _ (show Function.Injective emb from
      Sym2.map.injective Subtype.val_injective), Set.ncard_coe_finset] at h
    exact h
  have bound (i : Fin 11) (v : V) (hv : v ∈ B i) :
      (reach i v).card ≤ perHead u (cnt p 7) i := by
    dsimp only [reach, perHead]
    by_cases hi : i.val < 4
    · rw [if_pos hi, if_pos hi]
      rcases hf with hf | hf
      · rw [hf]
        refine le_trans (card_le_card ?_) (hp.2.2.1 v (by rwa [col hv]))
        intro w hw
        obtain ⟨hu',g⟩ := mem_filter.mp hw
        exact mem_filter.mpr ⟨mem_univ _, (mem_union.mp hu').imp (fun a => col a) (fun a => col a), g⟩
      · have h8 : B 8 = ∅ := card_eq_zero.mp ((hsize 8).trans hf)
        have h9 : B 9 = ∅ := card_eq_zero.mp ((hsize 9).trans (by omega))
        simp [h8,h9]
    · rw [if_neg hi, if_neg hi]
      by_cases h8 : i = 8
      · rw [if_pos h8, if_pos h8]
        refine le_min ?_ ?_
        · refine le_trans (card_le_card ?_) (hp.2.1 v ((col hv).trans h8))
          intro w hw
          obtain ⟨hw',g⟩ := mem_filter.mp hw
          exact mem_filter.mpr ⟨mem_univ _, col hw', g⟩
        · exact (card_filter_le ..).trans (hsize 9).le
      · rw [if_neg h8, if_neg h8]
        refine card_biUnion_le.trans (sum_le_sum fun j _ => ?_)
        by_cases h : dir i j = true <;> simp [h,hsize]
  have budget : L.card ≤ ∑ i, u i * perHead u (cnt p 7) i := by
    refine card_biUnion_le.trans (sum_le_sum fun i _ => ?_)
    refine card_biUnion_le.trans ((sum_le_sum fun v hv =>
      card_image_le.trans (bound i v hv)).trans ?_)
    simp [hsize]
  by_contra! h
  exact bad ⟨T, ht', (Nat.mul_le_mul_left 50 (le.trans (budget.trans (billTail u _)))).trans h⟩

set_option maxHeartbeats 1000000 in
private lemma boxes {V : Type} [Fintype V] (G : SimpleGraph V) (p : V → Fin 11)
    (hp : Good G p)
    (bad : ¬ ∃ T : Finset V, T.card = Fintype.card V / 2 ∧
      50 * (G.induce (T : Set V)).edgeSet.ncard ≤ (Fintype.card V)^2) :
    Demand (Fintype.card V) (cnt p 0) (cnt p 1) (cnt p 2) (cnt p 3)
      (cnt p 4) (cnt p 5) (cnt p 6) (cnt p 7) (cnt p 8) (cnt p 9) (cnt p 10) := by
  intro X Y Z T A B C E F K O caps sz
  obtain ⟨hx,hy,hz,ht,ha,hb,hc,he,hf,hk,ho,hkf,hfull⟩ := caps
  apply testTail G p hp bad ![X,Y,Z,T,A,B,C,E,F,K,O]
  · intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
    · exact ht
    · exact ha
    · exact hb
    · exact hc
    · exact he
    · exact hf
    · exact hk
    · exact ho
  · exact hkf
  · exact hfull
  · simpa [Fin.sum_univ_succ, add_assoc] using sz

-- Two leading pairs and a capped tail. The cyclic quotas and the two
-- walls follow the three-coordinate proofs cited above.
-- A request for r cells with capacity x+y can be split integrally.
private lemma splitCell {r x y : ℕ} (h : r ≤ x+y) :
    ∃ i j : ℕ, i ≤ x ∧ j ≤ y ∧ i+j=r := by
  refine ⟨min x r, r-min x r, min_le_left _ _, ?_, ?_⟩ <;> omega


-- Two factors of controlled weighted sum.
private lemma product_bound {n a b : ℕ} (h : 5*(2*a+b) ≤ 2*n) :
    50*a*b ≤ n^2 := by
  have hh := Nat.mul_le_mul h h
  zify at hh ⊢
  linarith only [hh, sq_nonneg (2*(a:ℤ)-b)]

-- Distribute a total of p vertices among the three smaller directions.
-- Cyclically permuting the counts gives an exact average, even if 3 ∤ p.
set_option maxHeartbeats 1500000 in
private lemma triples {n p a b c e f k : ℕ}
    (kb : k ≤ b) (ke : k ≤ e) (kp : p ≤ 3*k)
    (pn : 5*p ≤ n) (size : 2*(a+c+f+p) ≤ n)
    (h : ∀ i j l : ℕ, i ≤ b → j ≤ e → l ≤ k → p ≤ i+j+l →
      n^2 < 50*(a*i+c*j+f*l)) : False := by
  let i := p/3
  let j := (p+1)/3
  let l := p-i-j
  have hi : i ≤ k := by unfold i; omega
  have hj : j ≤ k := by unfold j; omega
  have hl : l ≤ k := by unfold l j i; omega
  have eq : p = i+j+l := by unfold l j i; omega
  have ha := h i j l (hi.trans kb) (hj.trans ke) hl (by omega)
  have hc := h j l i (hj.trans kb) (hl.trans ke) hi (by omega)
  have hf := h l i j (hl.trans kb) (hi.trans ke) hj (by omega)
  have mid : 3*n^2 < 50*p*(a+c+f) := by
    linarith only [ha, hc, hf, congrArg (fun u => u*(a+c+f)) eq]
  have sub : 25*n*p ≤ 3*n^2+50*p^2 := by
    have h₀ : 10*p ≤ 3*n := by omega
    zify at h₀ pn ⊢
    linarith only [mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr pn)]
  linarith only [mid, sub, Nat.mul_le_mul_left p size]

-- When a full selection from the third direction is preferable, average
-- two choices for the rest. The second estimate averages two linear
-- upper bounds so that the resulting quadratic has a double root.
set_option maxHeartbeats 1500000 in
private lemma doubles {n q a c f k o : ℕ}
    (hk : 2*k ≤ q) (size : 2*(a+c+f+k+o+q) ≤ n)
    (branch : 10*q ≤ n ∨ (q ≤ f+o ∧ 5*(q+k) ≤ n))
    (h₁ : n^2 < 50*(a*q+f*k)) (h₂ : n^2 < 50*(c*q+f*k)) : False := by
  rcases branch with h | ⟨h, p⟩
  · have sub : 25*n*q ≤ 2*n^2+50*q^2 := by
      have h₀ : 5*q ≤ 2*n := by omega
      zify at h₀ h ⊢
      linarith only [mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr h)]
    linarith only [h₁, h₂, sub, Nat.mul_le_mul_left q size,
      Nat.mul_le_mul_left f hk, Nat.zero_le (q*o), Nat.zero_le (q*k)]
  · have ext : 2*(f+o)*k + q*q ≤ q*(f+o)+2*q*k := by
      zify at h hk ⊢
      linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hk)]
    have bound : 100*(a*q+c*q+2*f*k)+225*q^2 ≤ 60*n*q := by
      linarith only [ext, Nat.mul_le_mul_left q size, Nat.mul_le_mul_left q p,
        Nat.mul_le_mul_left q hk, Nat.zero_le (o*k)]
    zify at bound h₁ h₂
    linarith only [bound, h₁, h₂, sq_nonneg (15*(q:ℤ)-2*n)]

-- Comparing the other three orientations bounds the number W of
-- neighbours of the second direction left by the main selection.
set_option maxHeartbeats 3000000 in
private lemma exposure (N q b e L α m p x y z t l A B C D W : ℚ)
    (em : 0 ≤ e) (eb : e ≤ b) (ln : 0 ≤ l)
    (al : 0 < α) (defα : α = 2*N^2-b*L-e*(L+q-N))
    (qN : N ≤ q) (mL : m ≤ L) (sum : m+p ≤ 2*L) (Lq : L < q)
    (row : x+z = q+m) (other : y+t = q+p)
    (hA : 2*N^2 < b*m+e*A) (a₀ : A=y ∨ A+z=y+m)
    (hB : 2*N^2 < b*m+e*B) (b₀ : t ≤ B) (b₁ : B=t ∨ B+x=t+m)
    (hC : 2*N^2 < b*p+e*C) (c₀ : C=x ∨ C+t=x+p)
    (hD : 2*N^2 < b*p+e*D) (d₀ : D=z ∨ D+y=z+p)
    (w₀ : y ≤ W) (w₁ : W=y ∨ W+z+l=y+m) : e*W+α ≤ e*N := by
  have pair (u v : ℚ) (hu : 2*N^2 < b*m+e*u) (hv : 2*N^2 < b*p+e*v) :
      2*e*L+2*α+2*e*(q-N) < e*(u+v) := by
    linarith only [hu, hv, defα, mul_le_mul_of_nonneg_left sum (em.trans eb)]
  have reject (u v : ℚ) (h : 2*e*L+2*α+2*e*(q-N) < e*(u+v))
      (s : u+v ≤ 2*L) : False := by
    linarith only [h, al, mul_le_mul_of_nonneg_left s em, mul_le_mul_of_nonneg_left qN em]
  have ok (u v : ℚ) (h : 2*e*L+2*α+2*e*(q-N) < e*(u+v))
      (s : u+v+W ≤ 2*L+q) : e*W+α ≤ e*N := by
    linarith only [h, al, mul_le_mul_of_nonneg_left s em, mul_le_mul_of_nonneg_left qN em]
  rcases w₁ with hw | hw
  · rcases b₁ with hb | hb
    · have he : W+B+m ≤ 2*L+q := by linarith only [hw, hb, other, sum]
      linarith only [hB, defα, mul_le_mul_of_nonneg_left he em,
        mul_nonneg (sub_nonneg.mpr eb) (sub_nonneg.mpr mL)]
    · rcases c₀ with hc | hc
      · exact ok B C (pair B C hB hC) (by linarith only [hb, hc, hw, other, sum])
      · exact False.elim (reject B C (pair B C hB hC) (by linarith only [hb, hc, sum]))
  · have hz : z ≤ m := by linarith only [hw, w₀, ln]
    have hb : B=t := by
      rcases b₁ with h | h
      · exact h
      · linarith only [h, b₀, hz, row, mL, Lq]
    rcases d₀ with hd | hd
    · exact ok B D (pair B D hB hD) (by linarith only [hb, hd, hw, other, sum, ln])
    · exfalso
      apply reject A D (pair A D hA hD)
      rcases a₀ with ha | ha <;> linarith only [ha, hd, hz, sum]

-- The upper bound on W, combined with the two possible lower bounds
-- on c, rules out every value of the remaining row size.
set_option maxHeartbeats 4000000 in
private lemma balance (N q d b c e k m l W : ℚ)
    (np : 0 < N) (qp : N < q) (dp : N < d)
    (em : 0 ≤ e) (eb : e ≤ b) (ed : e ≤ d)
    (rel : b+e = q+d) (kl : 2*k ≤ q) (ll : 0 ≤ l)
    (ml : 2*(m+q)+d ≤ 5*N)
    (lm : l=m ∨ l+e=c) (le : l ≤ m)
    (conditions : (e ≤ q ∧ 2*N^2+e*q < (c+k+q)*q) ∨
      (q ≤ e ∧ 2*N^2 < (c+k)*q ∧ k+3*N ≤ 3*q))
    (main : 2*N^2 < b*(m-l)+(e+l)*W)
    (bound : e*W+(2*N^2-b*((5*N-d)/2-q)-e*((5*N-d)/2-N)) ≤ e*N) : False := by
  let L := (5*N-d)/2-q
  let w := d-N
  let r := q-N
  let α := 2*N^2-b*L-e*(L+q-N)
  let H := 2*N-e-L
  have wp : 0 ≤ w := sub_nonneg.mpr dp.le
  have rp : 0 ≤ r := sub_nonneg.mpr qp.le
  have hL : m ≤ L := by unfold L; linarith only [ml]
  have be : b = N+w/2+H := by unfold w H L; linarith only [rel]
  have hp : r ≤ 2*H := by unfold r H L; linarith only [rel, eb]
  have alpha : 2*α = w^2+w*r+2*(d-e)*r+2*r^2 := by
    unfold α L w r
    rw [show b = q+d-e by linarith only [rel]]
    ring
  have ap : 0 < α := by
    linarith only [alpha, mul_nonneg wp rp, mul_nonneg (sub_nonneg.mpr ed) rp,
      sq_nonneg r, sq_pos_of_pos (show 0 < w from sub_pos.mpr dp)]
  have bw : e*W+α ≤ e*N := by
    unfold α L
    linarith only [bound]
  have wn : W ≤ N := by
    by_contra! h
    linarith only [bw, ap, mul_le_mul_of_nonneg_left h.le em]
  have goal : 2*N^2+α < b*(m-l)+(e+l)*N := by
    linarith only [main, bw, mul_le_mul_of_nonneg_left wn ll]
  have bn : 2*N^2+α < b*(L-l)+(e+l)*N := by
    linarith only [goal, mul_le_mul_of_nonneg_left hL (em.trans eb)]
  have Np : 0 ≤ N := np.le
  rcases lm with h | h
  · rw [← h] at goal
    linarith only [goal, ap, mul_le_mul_of_nonneg_left (show e+l ≤ 2*N by
      unfold L at hL; linarith only [rel, eb, qp, h, hL]) Np]
  let u := L-l
  have up : 0 ≤ u := sub_nonneg.mpr (le.trans hL)
  have ul : u ≤ L := sub_le_self _ ll
  have basic : 2*N*H+2*α < (w+2*H)*u := by
    have hu : L-l = u := rfl
    rw [hu, be] at bn
    have hl : l = 2*N-e-H-u := by unfold u H; ring
    rw [hl] at bn
    linarith only [bn]
  have tangent : (2*N-2*r)*q ≤ 2*N^2 := by
    unfold r
    linarith only [sq_nonneg (q-N)]
  have pq : 0 < q := np.trans qp
  have lu : u+l=L := by unfold u; ring
  have Lw : 2*L+w+2*r=2*N := by unfold L w r; ring
  have rq : q=N+r := by unfold r; ring
  have Lh : H+e+L=2*N := by unfold H; ring
  rcases conditions with ⟨eq,hc⟩ | ⟨qe,hc,hk⟩
  · have cl : 2*N-2*r+e ≤ c+k+q := by
      apply le_of_mul_le_mul_right _ pq
      linarith only [hc, tangent]
    have ub : 2*u ≤ N+5*r-w := by
      linarith only [h, lu, Lw, rq, cl, kl]
    have uh : w ≤ 2*H := by unfold w H L; linarith only [eq]
    have un : u ≤ N := by linarith only [ul, Lw, wp, rp]
    linarith only [basic, alpha, mul_nonneg (sub_nonneg.mpr uh) (sub_nonneg.mpr un),
      mul_le_mul_of_nonneg_left ub wp, sq_nonneg (w-r), mul_nonneg (sub_nonneg.mpr ed) rp]
  · have cl : 2*N-2*r ≤ c+k := by
      apply le_of_mul_le_mul_right _ pq
      linarith only [hc, tangent]
    have ub : 2*u ≤ 9*r := by
      linarith only [h, lu, Lh, rq, cl, hk, hp]
    have un : 4*u ≤ 3*N := by
      have wr : r ≤ w := by unfold r w; linarith only [qe, ed]
      linarith only [ub, ul, Lw, wr]
    have ub₂ : u^2 ≤ 4*N*r := by
      linarith only [mul_le_mul ub un (by positivity) (by positivity),
        mul_nonneg Np rp]
    have al : (w+r)^2 ≤ 2*α := by
      have hh : w ≤ r+2*(d-e) := by unfold w r; linarith only [rel, eb]
      linarith only [alpha, mul_le_mul_of_nonneg_right hh rp]
    linarith only [basic, ub₂, al, sq_nonneg (u-2*(w+r)),
      mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr (show u ≤ N by linarith only [un, Np]))]

-- An exterior test takes b vertices in one direction, and j vertices
-- in a direction from the other pair. Leave the opposite corner intact.
private def Test (n d x y z b c : ℕ) : Prop :=
  ∀ j X Y Z : ℕ, j ≤ c → X ≤ x → Y ≤ y → Z ≤ z →
    x+y+z+d ≤ b+j+X+Y+Z → n^2 < 50*(b*(X+Z)+j*(X+Y))

private lemma row_size {n d q x y z t b c e : ℕ}
    (c₁ : Test n d x y z b c) (c₂ : Test n d z t x b e)
    (ord : e ≤ b) (ce : e ≤ c) (eq : b+e=q+d)
    (half : x+y+z+t+d = n/2) : q ≤ x+z := by
  by_contra! h
  let Y := min y (x+y+z+t-q)
  let T := x+y+z+t-q-Y
  have hc := c₁ e 0 Y 0 ce (Nat.zero_le _) (by unfold Y; omega) (Nat.zero_le _)
    (by unfold Y; omega)
  have he := c₂ e 0 T 0 le_rfl (Nat.zero_le _) (by unfold T Y; omega) (Nat.zero_le _)
    (by unfold T Y; omega)
  simp at hc he
  by_cases large : x+y+z+t ≤ q
  · have hy : Y=0 := by unfold Y; omega
    simp [hy] at hc
  have lo : 2*(2*e+Y+T) ≤ n := by unfold T Y; omega
  have ub : 32*e*(Y+T) ≤ n^2 := by
    have hh := Nat.mul_le_mul lo lo
    zify at hh ⊢
    linarith only [hh, sq_nonneg (2*(e:ℤ)-Y-T)]
  linarith only [hc, he, ub, Nat.zero_le (n^2)]

private lemma select_row {n d q x y z b c e m : ℕ}
    (test : Test n d x y z b c) (eq : b+e=q+d) (row : x+z=q+m)
    (l : ℕ) (hl : l ≤ m) (hc : e+l ≤ c) :
    n^2 < 50*(b*(m-l)+(e+l)*(y+(m-l-z))) := by
  let X := m-l-z
  let Z := m-l-X
  have hs : X+Z=m-l := by unfold Z X; omega
  have h := test (e+l) X y Z hc (by unfold X; omega) le_rfl (by unfold Z X; omega)
    (by omega)
  rw [hs, add_comm X y] at h
  exact h

-- Keep each truncated subtraction out of the larger inequality context.
private lemma spill (a b c : ℕ) :
    a + (b-c) = a ∨ a + (b-c) + c = a+b := by omega

private lemma spill_more (a b c l : ℕ) :
    a + (b-l-c) = a ∨ a + (b-l-c) + c + l = a+b := by omega

private lemma inc_cases (m c e : ℕ) (he : e ≤ c) :
    min m (c-e) = m ∨ min m (c-e)+e = c := by omega

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma lighter {n d q x y z t b c e m p k : ℕ}
    (xx : Test n d x y z b c) (zz : Test n d z t x b e)
    (yy : Test n d y x t b c) (tt : Test n d t z y b e)
    (ord : e ≤ b) (ce : e ≤ c) (ed : e ≤ d) (eq : b+e=q+d)
    (half : x+y+z+t+d=n/2) (row : x+z=q+m) (other : y+t=q+p) (mp : m ≤ p)
    (nn : 0 < n) (nq : n < 10*q) (nd : n < 10*d) (kq : 2*k ≤ q)
    (alt : (e ≤ q ∧ n^2+50*e*q < 50*(c+k+q)*q) ∨
      (q ≤ e ∧ n^2 < 50*(c+k)*q ∧ 10*k+3*n ≤ 30*q)) : False := by
  let l := min m (c-e)
  have lm : l ≤ m := min_le_left _ _
  have lc : e+l ≤ c := by clear * - ce; unfold l; omega
  let A := y+(m-z)
  let B := t+(m-x)
  let C := x+(p-t)
  let D := z+(p-y)
  let W := y+(m-l-z)
  have hA : n^2 < 50*(b*m+e*A) := by
    simpa [A] using select_row xx eq row 0 (Nat.zero_le _) (by simpa using ce)
  have hB : n^2 < 50*(b*m+e*B) := by
    simpa [B] using select_row zz eq ((add_comm z x).trans row) 0 (Nat.zero_le _) (by simp)
  have hC : n^2 < 50*(b*p+e*C) := by
    simpa [C] using select_row yy eq other 0 (Nat.zero_le _) (by simpa using ce)
  have hD : n^2 < 50*(b*p+e*D) := by
    simpa [D] using select_row tt eq ((add_comm t y).trans other) 0 (Nat.zero_le _) (by simp)
  have hW : n^2 < 50*(b*(m-l)+(e+l)*W) := select_row xx eq row l lm lc
  let N := (n : ℚ)/10
  let L := (5*N-d)/2-q
  let α := 2*N^2-b*L-e*(L+q-N)
  have np : 0 < N := by unfold N; positivity
  have qp : N < q := by
    have hn : (n : ℚ) < 10*(q:ℚ) := by exact_mod_cast nq
    unfold N
    linarith only [hn]
  have dp : N < d := by
    have hn : (n : ℚ) < 10*(d:ℚ) := by exact_mod_cast nd
    unfold N
    linarith only [hn]
  have em : (0 : ℚ) ≤ (e:ℚ) := by positivity
  have eb : (e : ℚ) ≤ b := by exact_mod_cast ord
  have de : (e : ℚ) ≤ d := by exact_mod_cast ed
  have rel : (b:ℚ)+e=(q:ℚ)+d := by exact_mod_cast eq
  have sum : (m:ℚ)+p ≤ 2*L := by
    have h : (2:ℚ)*((m:ℚ)+p+2*(q:ℚ)+d) ≤ n := by
      exact_mod_cast (show 2*(m+p+2*q+d) ≤ n by clear * - half row other; omega)
    unfold L N
    linarith only [h]
  have mL : (m:ℚ) ≤ L := by
    have h : (m:ℚ) ≤ p := by exact_mod_cast mp
    linarith only [sum, h]
  have al : 0 < α := by
    have alpha : 2*α = ((d:ℚ)-N)^2+((d:ℚ)-N)*(q-N)+2*(d-(e:ℚ))*(q-N)+2*((q:ℚ)-N)^2 := by
      unfold α L
      rw [show (b:ℚ)=q+(d:ℚ)-e by linarith only [rel]]
      ring
    linarith only [alpha, mul_nonneg (sub_nonneg.mpr dp.le) (sub_nonneg.mpr qp.le),
      mul_nonneg (sub_nonneg.mpr de) (sub_nonneg.mpr qp.le),
      sq_nonneg ((q:ℚ)-N), sq_pos_of_pos (sub_pos.mpr dp)]
  have scale (r s u : ℕ) (h : n^2 < 50*(b*r+s*u)) :
      2*N^2 < b*(r:ℚ)+s*(u:ℚ) := by
    have h' : (n:ℚ)^2 < 50*(b*(r:ℚ)+s*(u:ℚ)) := by exact_mod_cast h
    unfold N
    linarith only [h']
  have bw := exposure N q b e L α m p x y z t l A B C D W em eb (by positivity)
    al rfl qp.le mL sum (by unfold L; linarith only [dp, qp, np])
    (by exact_mod_cast row) (by exact_mod_cast other)
    (scale m e A hA) (by exact_mod_cast (spill y m z))
    (scale m e B hB) (by exact_mod_cast (show t ≤ B from Nat.le_add_right _ _))
    (by exact_mod_cast (spill t m x))
    (scale p e C hC) (by exact_mod_cast (spill x p t))
    (scale p e D hD) (by exact_mod_cast (spill z p y))
    (by exact_mod_cast (show y ≤ W from Nat.le_add_right _ _))
    (by exact_mod_cast (spill_more y m z l))
  refine balance N q d b c e k m l W np qp dp em eb de rel (by exact_mod_cast kq)
    (by positivity) (by unfold L at mL; linarith only [mL])
    (by exact_mod_cast (inc_cases m c e ce))
    (by exact_mod_cast lm) ?_ ?_ ?_
  · rcases alt with ⟨le,h⟩ | ⟨le,h,hk⟩
    · have h' : (n:ℚ)^2+50*(e:ℚ)*q < 50*((c:ℚ)+k+q)*q := by exact_mod_cast h
      left
      refine ⟨by exact_mod_cast le, ?_⟩
      unfold N
      linarith only [h']
    · have h' : (n:ℚ)^2 < 50*((c:ℚ)+k)*q := by exact_mod_cast h
      have hk' : (10:ℚ)*k+3*(n:ℚ) ≤ 30*(q:ℚ) := by exact_mod_cast hk
      right
      refine ⟨by exact_mod_cast le, ?_, ?_⟩
      · unfold N
        linarith only [h']
      · unfold N
        linarith only [hk']
  · have hs := scale (m-l) (e+l) W hW
    rw [Nat.cast_sub lm, Nat.cast_add] at hs
    exact hs
  · unfold α L at bw
    linarith only [bw]


-- Both uses of the threshold n/10 reduce to the same quadratic.
private lemma threshold {n d : ℕ} (h : 10*d ≤ n) :
    25*n*d ≤ 2*n^2+50*d^2 := by
  have h₀ : 5*d ≤ 2*n := by omega
  zify at h₀ h ⊢
  linarith only [mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr h)]

private lemma large {n d x y z t a b c e f k o : ℕ}
    (demand : Demand n x y z t a b c e f k o)
    (half : x+y+z+t+d = n/2) (ab : b ≤ a) (hb : d ≤ b) : n < 10*d := by
  have h₁ := demand x y z t d 0 0 0 0 0 0
    ⟨le_rfl, le_rfl, le_rfl, le_rfl, hb.trans ab, Nat.zero_le _, Nat.zero_le _,
      Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, le_rfl, Or.inr rfl⟩ (by simpa using half.ge)
  have h₂ := demand x y z t 0 d 0 0 0 0 0
    ⟨le_rfl, le_rfl, le_rfl, le_rfl, Nat.zero_le _, hb, Nat.zero_le _,
      Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, le_rfl, Or.inr rfl⟩ (by simpa using half.ge)
  simp [cost] at h₁ h₂
  by_contra! h
  linarith only [h₁, h₂, threshold h, Nat.mul_le_mul_left d
    (show 2*(x+y+z+t+d) ≤ n by omega)]

private lemma mixed {n Q x y z t a b c e f k o : ℕ}
    (demand : Demand n x y z t a b c e f k o)
    (ce : e ≤ c) (kf : k ≤ f)
    (sz : a+c+f+o+k+Q=n/2) (room : n/2+Q ≤ x+y+z+t+b+e) :
    n^2 + 50*min e Q*(f+o) < 50*(c*Q+f*(min e k)+(f+o)*Q) := by
  have enough : Q ≤ min e Q+y+t := by
    by_contra! h
    have hh := demand x 0 z 0 0 b 0 0 0 0 0
      ⟨le_rfl, Nat.zero_le _, le_rfl, Nat.zero_le _, Nat.zero_le _, le_rfl, Nat.zero_le _,
        Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, le_rfl, Or.inr rfl⟩ (by omega)
    simp [cost] at hh
  obtain ⟨Y,T,hy,ht,hyt⟩ := splitCell (show Q-min e Q ≤ y+t by omega)
  have h : Y+T+min e Q = Q := by omega
  have hh := demand 0 Y 0 T a 0 c (min e Q) f k o
    ⟨Nat.zero_le _, hy, Nat.zero_le _, ht, le_rfl, Nat.zero_le _, le_rfl,
      min_le_left _ _, le_rfl, le_rfl, le_rfl, kf, Or.inl rfl⟩ (by omega)
  simp [cost] at hh
  linarith only [hh, Nat.mul_le_mul_right T ((min_le_left e Q).trans ce),
    congrArg (fun u => (c+f+o)*u) h]

private lemma no_small {n a c e f k o Q : ℕ}
    (fit : 2*(a+c+f+o+k+Q) ≤ n)
    (ca : n^2 < 50*(a*Q+f*k))
    (cb : n^2+50*min e Q*(f+o) < 50*(c*Q+f*k+(f+o)*Q))
    (r : f+o ≤ Q) (jk : k ≤ min e Q) : n < 10*Q := by
  by_contra! h
  linarith only [ca, cb, threshold h, Nat.mul_le_mul_left Q fit,
    Nat.mul_le_mul_right (f+o) jk, Nat.mul_le_mul_left k r, Nat.zero_le (o*k)]

private lemma alternatives {n a c e f k o Q q : ℕ}
    (fit : 2*(a+c+f+o+k+Q) ≤ n)
    (ca : n^2 < 50*(a*Q+f*k))
    (cb : n^2+50*min e Q*(f+o) < 50*(c*Q+f*k+(f+o)*Q))
    (r : f+o ≤ Q) (Qk : 2*k ≤ Q) (bottom : n < 10*Q)
    (hn : 0 < n) (qQ : Q ≤ q) :
    (e ≤ q ∧ n^2+50*e*q < 50*(c+k+q)*q) ∨
    (q ≤ e ∧ n^2 < 50*(c+k)*q ∧ 10*k+3*n ≤ 30*q) := by
  have cc := Nat.mul_le_mul_left c qQ
  have fk := Nat.mul_le_mul_right k (show f ≤ q by omega)
  rcases le_total e q with h | h
  · left
    refine ⟨h, ?_⟩
    have rect : (f+o)*Q+e*q ≤ (f+o)*min e Q+q*q := by
      by_cases le : e ≤ Q
      · rw [min_eq_left le]
        have rq : f+o ≤ q := r.trans qQ
        zify at rq h qQ ⊢
        linarith only [mul_nonneg (sub_nonneg.mpr rq) (sub_nonneg.mpr h),
          mul_le_mul_of_nonneg_left qQ (show 0 ≤ (f:ℤ)+o by positivity)]
      · rw [min_eq_right (show Q ≤ e by omega)]
        linarith only [Nat.mul_le_mul_right q h]
    linarith only [cb, cc, fk, rect]
  · rw [min_eq_right (qQ.trans h)] at cb
    right
    refine ⟨h, by linarith only [cb, cc, fk], ?_⟩
    have ub : 2*n^2+50*Q*k+50*Q^2 < 25*n*Q := by
      linarith only [ca, cb, Nat.mul_le_mul_left Q fit,
        Nat.mul_le_mul_right (f+o) Qk, Nat.zero_le (o*k)]
    apply le_of_mul_le_mul_left _ hn
    have sq : 20*n*Q ≤ n^2+100*Q^2 := by
      zify
      linarith only [sq_nonneg ((n:ℤ)-10*Q)]
    linarith only [sq, ub, Nat.mul_le_mul_right k bottom.le, Nat.mul_le_mul_left n qQ]

set_option maxHeartbeats 1500000 in
private lemma outside {n d q x y z t a b c e f k o : ℕ}
    (demand : Demand n x y z t a b c e f k o)
    (half : x+y+z+t+d = n/2)
    (ab : b ≤ a) (eb : e ≤ b) (ce : e ≤ c) (ed : e ≤ d)
    (rel : b+e=q+d) (hn : 0 < n) (nq : n < 10*q) (nd : n < 10*d) (kq : 2*k ≤ q)
    (alt : (e ≤ q ∧ n^2+50*e*q < 50*(c+k+q)*q) ∨
      (q ≤ e ∧ n^2 < 50*(c+k)*q ∧ 10*k+3*n ≤ 30*q)) : False := by
  have xx : Test n d x y z b c := by
    intro J X Y Z cj hx hy hz size
    have hh := demand X Y Z t b 0 J 0 0 0 0
      ⟨hx,hy,hz,le_rfl,ab,Nat.zero_le _,cj,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,
        Nat.zero_le _,le_rfl, Or.inr rfl⟩ (by clear * - half size; omega)
    simpa [cost] using hh
  have zz : Test n d z t x b e := by
    intro J X Y Z cj hx hy hz size
    have hh := demand Z y X Y b 0 0 J 0 0 0
      ⟨hz,le_rfl,hx,hy,ab,Nat.zero_le _,Nat.zero_le _,cj,Nat.zero_le _,Nat.zero_le _,
        Nat.zero_le _,le_rfl, Or.inr rfl⟩ (by clear * - half size; omega)
    simpa [cost, add_comm, add_left_comm, add_assoc] using hh
  have yy : Test n d y x t b c := by
    intro J X Y Z cj hx hy hz size
    have hh := demand Y X z Z 0 b J 0 0 0 0
      ⟨hy,hx,le_rfl,hz,Nat.zero_le _,le_rfl,cj,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,
        Nat.zero_le _,le_rfl, Or.inr rfl⟩ (by clear * - half size; omega)
    simpa [cost, add_comm, add_left_comm, add_assoc] using hh
  have tt : Test n d t z y b e := by
    intro J X Y Z cj hx hy hz size
    have hh := demand x Z Y X 0 b 0 J 0 0 0
      ⟨le_rfl,hz,hy,hx,Nat.zero_le _,le_rfl,Nat.zero_le _,cj,Nat.zero_le _,Nat.zero_le _,
        Nat.zero_le _,le_rfl, Or.inr rfl⟩ (by clear * - half size; omega)
    simpa [cost, add_comm, add_left_comm, add_assoc] using hh
  have flipped : y+x+t+z+d = n/2 := by clear * - half; omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (row_size xx zz eb ce rel half)
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (row_size yy tt eb ce rel flipped)
  rcases le_total u v with h | h
  · exact lighter xx zz yy tt eb ce ed rel half hu hv h hn nq nd kq alt
  · exact lighter yy tt xx zz eb ce ed rel flipped hv hu h hn nq nd kq alt

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 8192 in
private lemma innerCase (n x y z t a b c e f k o : ℕ)
    (tot : x+y+z+t+a+b+c+e+f+k+o = n)
    (ab : b ≤ a) (ce : e ≤ c) (kf : k ≤ f) (eb : e ≤ b) (alpha : 5*(x+y+z+t) ≤ 2*n)
    (wall : 2*(x+y+z+t+e) ≤ n)
    (demand : Demand n x y z t a b c e f k o) : False := by
  let d := n/2-(x+y+z+t)
  have half : x+y+z+t+d = n/2 := by unfold d; omega
  let D := n - n/2 - (x+y+z+t)
  have eqD : x+y+z+t+D+n/2 = n := by unfold D; omega
  have ed : e ≤ d := by omega
  have dD : d ≤ D := by omega
  have deficit : a+c+f+o < n/2 := by
    by_contra! h
    have hh := demand 0 0 0 0 a 0 c 0 f 0 o
      ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, le_rfl, Nat.zero_le _,
        le_rfl, Nat.zero_le _, le_rfl, Nat.zero_le _, le_rfl, Nat.zero_le _, Or.inl rfl⟩ (by simpa using h)
    simp [cost] at hh
  let p := n/2-(a+c+f+o)
  have ep : a+c+f+o+p = n/2 := by unfold p; omega
  have sp : p+D = b+e+k := by omega
  have inner (i j l : ℕ) (ib : i ≤ b) (je : j ≤ e) (lk : l ≤ k) (sz : p ≤ i+j+l) :
      n^2 < 50*(a*i+c*j+f*l) := by
    have h := demand 0 0 0 0 a i c j f l o
      ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, le_rfl, ib, le_rfl,
        je, le_rfl, lk, le_rfl, lk.trans kf, Or.inl rfl⟩ (by clear * - ep sz; omega)
    simp [cost] at h
    exact lt_of_lt_of_le h (by gcongr; exact min_le_right _ _)
  have hd : d ≤ b → n < 10*d := large demand half ab
  have sm (h : 10*D ≤ n) : b < d := by
    by_contra! hb
    have hh := hd hb
    omega
  have pn : 5*p ≤ n := by omega
  -- Unlike the three-pair case, the total k of the remaining minorities
  -- may exceed the second largest minority e. Each large-side vertex
  -- still has at most e neighbors on the small side of the tail.
  by_cases ke : k ≤ e
  case neg =>
    by_cases pk : p ≤ 3*e
    · exact triples eb le_rfl pk pn (by omega) (fun i j l hi hj hl =>
        inner i j l hi hj (by omega))
    by_cases full : p ≤ k+e
    · have hh := demand 0 0 0 0 a 0 c e f k o (by omega) (by omega)
      simp [cost, min_eq_left (show e ≤ k by omega)] at hh
      have h₀ : 10*p ≤ 3*n := by omega
      have sub : 25*n*p ≤ 3*n^2+50*p^2 := by
        zify at h₀ pn ⊢
        linarith only [mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr pn)]
      linarith only [sub, hh, Nat.mul_le_mul_left (c+f) (show 3*e ≤ p by omega),
        Nat.mul_le_mul_left p (show 2*(c+f+p) ≤ n by omega)]
    let Q := p-k
    have eq : Q+k = p := by unfold Q; omega
    have nd := hd (by omega)
    have cb := mixed (Q := Q) demand ce kf (by omega) (by omega)
    rw [min_eq_left (show e ≤ k by omega), min_eq_left (show e ≤ Q by omega)] at cb
    have z₀ := product_bound (n := n) (a := Q) (b := c+f+o) (by omega)
    linarith only [cb, z₀, Nat.zero_le (e*o)]
  by_cases pk : p ≤ 3*k
  · exact triples (ke.trans eb) ke pk pn (by omega) inner
  let Q := p-k
  have eq : Q+k = p := by unfold Q; omega
  have Qk : 2*k ≤ Q := by omega
  have sz : a+c+f+o+k+Q=n/2 := by omega
  have fit : 2*(a+c+f+o+k+Q) ≤ n := by omega
  have ca : n^2 < 50*(a*Q+f*k) := by
    simpa using inner Q 0 k (by omega) (Nat.zero_le _) le_rfl (by omega)
  have low (qe : Q ≤ e) (hbr : 10*Q ≤ n ∨ (Q ≤ f+o ∧ 5*(Q+k) ≤ n)) : False := by
    have h₂ := inner 0 Q k (Nat.zero_le _) qe le_rfl (by omega)
    simp only [mul_zero, zero_add] at h₂
    exact doubles Qk (by omega) hbr ca h₂
  by_cases small : 10*D ≤ n
  · have hb := sm small
    exact low (by omega) (.inl (by omega))
  have cb := mixed (Q := Q) demand ce kf sz (by omega)
  rw [min_eq_right ke] at cb
  by_cases r : Q ≤ f+o
  · by_cases qe : Q ≤ e
    · exact low qe (.inr ⟨r, by omega⟩)
    rw [min_eq_left (show e ≤ Q by omega)] at cb
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le ce
    have z₀ := product_bound (n := n) (a := Q) (b := f+o+k+v) (by omega)
    have cross : e*Q+k*(f+o) ≤ e*(f+o)+k*Q := by
      zify at ke r ⊢
      linarith only [mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr ke)]
    linarith only [cb, z₀, cross, Nat.zero_le (o*k), congrArg (fun s => s*Q) hv]
  have rq : f+o ≤ Q := by omega
  have bottom := no_small fit ca cb rq (le_min ke (by omega))
  -- The outer construction removes q vertices. At odd n this is one
  -- more than Q, because the construction starts on the opposite side.
  let q := b+e-d
  have rel : b+e=q+d := by unfold q; omega
  have nd : n < 10*d := by
    by_cases h : d ≤ b
    · exact hd h
    · omega
  have qQ : Q ≤ q := by omega
  have hn : 0 < n := by omega
  have alt := alternatives fit ca cb rq Qk bottom hn qQ
  exact outside demand half ab eb ce ed rel hn (by omega) nd (by omega) alt

-- x touches both chosen directions, y only the first, z only the second,
-- t neither. The two chosen directions do not meet each other.
private def Obstruction (n d x y z t a b : ℕ) : Prop :=
  ∀ i j X Y Z T : ℕ, i ≤ a → j ≤ b → X ≤ x → Y ≤ y → Z ≤ z → T ≤ t →
    x+y+z+t+d ≤ i+j+X+Y+Z+T → n^2 < 50 * (i*(X+Y)+j*(X+Z))

private lemma squares (a b : ℕ) : 2*a*b ≤ a^2+b^2 := by
  zify
  nlinarith [sq_nonneg ((a : ℤ) - b)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma cell {n d x y z t a b : ℕ}
    (h : Obstruction n d x y z t a b) (ha : d ≤ a) (hb : d ≤ b)
    (hs : 2*(x+y+z+t+d) ≤ n) (hd : n < 10*d) (lower : 2*d ≤ x+y+z+t)
    (order : x ≤ t ∨ x < d) : 10*t < n := by
  by_cases hx : d ≤ x
  · have hxt : x ≤ t := by omega
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hx
    have hc := h d d r y z t ha hb (by omega) le_rfl le_rfl le_rfl (by omega)
    have h₀ : 2*(2*r+y+z+3*d) ≤ n := by omega
    have h₁ := Nat.mul_le_mul_left d h₀
    -- (10d-n)(15d-n) is nonnegative.
    have cross : 25*n*d ≤ 150*d^2+n^2 := by
      obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show n ≤ 10*d by omega)
      obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (show n ≤ 15*d by omega)
      nlinarith only [Nat.zero_le (u*v), congrArg (fun k => k*v) hu,
        congrArg (fun k => k*n) hv, congrArg (fun k => k*d) hv]
    nlinarith only [hc, h₁, cross]
  · let T := min t (x+y+z+t-d)
    let Y := min y (x+y+z+t-d-T)
    let Z := x+y+z+t-d-T-Y
    have hc := h d d 0 Y Z T ha hb (Nat.zero_le _)
      (by unfold Y; omega) (by unfold Z Y T; omega) (by unfold T; omega)
      (by unfold Z Y T; omega)
    have hyz : 0 < Y+Z := by
      by_contra! h₀
      have hY : Y = 0 := by omega
      have hZ : Z = 0 := by omega
      simp [hY, hZ] at hc
    have hh : 2*(Y+Z+2*d+t) ≤ n := by dsimp only [Z, Y, T] at hyz ⊢; omega
    by_contra! ht
    nlinarith only [hc, Nat.mul_le_mul_left d hh,
      Nat.mul_le_mul_left d ht, squares n (10*d)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma charge {n d x y z t a b : ℕ}
    (h : Obstruction n d x y z t a b) (ha : d ≤ a) (hb : d ≤ b)
    (hx : 10*x < n) (hy : 10*y < n) (hz : 10*z < n)
    (hd : n < 10*d) (upper : 6*d ≤ n) :
    n^2 + 50*a^2 + 10*n*d < 50*d*(x+y+z) + 10*n*a := by
  have ha' : a < x+y := by
    by_contra! hc
    have ht := h (x+y) d 0 0 z t hc hb (Nat.zero_le _) (Nat.zero_le _)
      le_rfl le_rfl (by omega)
    nlinarith only [ht, Nat.mul_le_mul upper (show 10*z ≤ n by omega)]
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le ha'.le
  have he := h a d 0 r z t le_rfl hb (Nat.zero_le _) (by omega) le_rfl le_rfl (by omega)
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le ha
  have hxy : 5*(x+y) ≤ n := by omega
  nlinarith only [he, Nat.mul_le_mul_left w hxy, congrArg (fun k => k*a) hr,
    congrArg (fun k => k*(x+y)) hw, congrArg (fun k => k*n) hw]


-- The two complementary candidates delete d vertices in one of the
-- first two inner pairs. Use the larger of the two pair sums.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma algebra (n d s a b c e f k o : ℚ)
    (hn : 0 ≤ n) (hs : 0 ≤ s) (hd : n < 10*d)
    (fa : 0 ≤ f) (ka : 0 ≤ k) (oa : 0 ≤ o)
    (tot : s+a+b+c+e+f+k+o = n) (sl : 2*(s+d) ≤ n)
    (ab : b ≤ a) (ce : e ≤ c) (db : d ≤ b) (de : d ≤ e)
    (agg : 4*n^2+50*(a^2+b^2+c^2+e^2)+40*n*d < 150*d*s+10*n*(a+b+c+e))
    (h₁ : n^2+50*a*d < 50*(a*b+c*e+f*k))
    (h₂ : n^2+50*c*d < 50*(a*b+c*e+f*k)) : False := by
  let D := 10*d-n
  let M := a+b+c+e-4*d
  let L := n-2*(s+d)
  have dp : 0 ≤ D := by unfold D; linarith
  have mp : 0 ≤ M := by unfold M; linarith
  have lp : 0 ≤ L := by unfold L; linarith
  have ll : L ≤ n := by unfold L; linarith
  have sum4 : (a+b+c+e)^2 ≤ 4*(a^2+b^2+c^2+e^2) := by
    linarith only [sq_nonneg (a-b), sq_nonneg (c-e), sq_nonneg (a+b-c-e)]
  have pow : 100*M^2+80*D*M+28*D^2+60*n*L+60*D*L < 4*n*D := by
    unfold M D L
    linarith only [agg, sum4]
  have bd : 7*D ≤ n := by
    by_contra! h
    linarith only [pow, mul_nonneg dp (sub_nonneg.mpr h.le), sq_nonneg M,
      mul_nonneg dp mp, mul_nonneg hn lp, mul_nonneg dp lp]
  have bm : 25*M ≤ n := by
    by_contra! h
    linarith only [pow, sq_nonneg (n-14*D), mul_nonneg dp mp,
      mul_nonneg hn lp, mul_nonneg dp lp, sq_nonneg n,
      mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ 25*M+n by linarith)]
  have pair : 4*f*k ≤ (f+k+o)^2 := by
    linarith only [sq_nonneg (f-k), mul_nonneg oa (show 0 ≤ 2*f+2*k+o by linarith)]
  have upper : n^2*8 < 50*((4*d+M)*(2*d+M)+2*(f+k+o)^2) := by
    unfold M at bm ⊢
    rcases le_total (c+e) (a+b) with h | h
    · have hp : 0 ≤ 2*d-(a+b-(c+e)) := by linarith
      linarith only [h₁, pair, sq_nonneg (a-b), sq_nonneg (c-e),
        mul_nonneg (sub_nonneg.mpr h) hp,
        mul_nonneg (show 0 ≤ d by linarith) (sub_nonneg.mpr ab)]
    · have hp : 0 ≤ 2*d-(c+e-(a+b)) := by linarith
      linarith only [h₂, pair, sq_nonneg (a-b), sq_nonneg (c-e),
        mul_nonneg (sub_nonneg.mpr h) hp,
        mul_nonneg (show 0 ≤ d by linarith) (sub_nonneg.mpr ce)]
  have fk : f+k+o = n/5-3*D/10-M+L/2 := by unfold M D L; linarith
  have dd : d = (D+n)/10 := by unfold D; ring
  rw [fk, dd] at upper
  linarith only [upper, pow, mul_nonneg mp (sub_nonneg.mpr bm),
    mul_nonneg mp (sub_nonneg.mpr bd), mul_nonneg lp (sub_nonneg.mpr ll),
    sq_nonneg D, mul_nonneg hn dp, mul_nonneg hn mp, mul_nonneg hn lp,
    mul_nonneg dp lp, mul_nonneg mp lp]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma outerCase (n d x y z t a b c e f k o : ℕ)
    (tot : x+y+z+t+a+b+c+e+f+k+o = n) (half : x+y+z+t+d = n/2)
    (wall : n ≤ 2*(x+y+z+t+e))
    (ab : b ≤ a) (ce : e ≤ c) (eb : e ≤ b) (de : d ≤ e)
    (h₁ : Obstruction n d x z y t a c)
    (h₂ : Obstruction n d y x t z c b)
    (h₃ : Obstruction n d t y z x b e)
    (h₄ : Obstruction n d z t x y e a)
    (core₁ : n^2 < 50*(a*(b-d)+c*e+f*k))
    (core₂ : n^2 < 50*(a*b+c*(e-d)+f*k)) : False := by
  have da : d ≤ a := by omega
  have db : d ≤ b := by omega
  have dc : d ≤ c := by omega
  have lower : 2*d ≤ x+y+z+t := by omega
  have upper : 6*d ≤ n := by omega
  have sl : 2*(x+y+z+t+d) ≤ n := by omega
  have hd : n < 10*d := by
    by_contra! hk
    have hu := h₁ d 0 x z y t da (Nat.zero_le _) le_rfl le_rfl le_rfl le_rfl (by omega)
    have hv := h₃ d 0 t y z x db (Nat.zero_le _) le_rfl le_rfl le_rfl le_rfl (by omega)
    have cross : 25*n*d ≤ 2*n^2+50*d^2 := by
      zify at hk ⊢
      linarith only [mul_nonneg (sub_nonneg.mpr hk)
        (show 0 ≤ 2*(n : ℤ)-5*d by linarith)]
    linarith only [hu, hv, cross, Nat.mul_le_mul_left d sl]
  have hxt : 10*x < n ∧ 10*t < n := by
    rcases le_total x t with h | h
    · have ht := cell h₁ da dc (by omega) hd (by omega) (.inl h)
      omega
    · have hx := cell h₃ db de (by omega) hd (by omega) (.inl h)
      omega
  have hyz : 10*y < n ∧ 10*z < n := by
    rcases le_total y z with h | h
    · have hz := cell h₂ dc db (by omega) hd (by omega) (.inl h)
      omega
    · have hy := cell h₄ de da (by omega) hd (by omega) (.inl h)
      omega
  have agg : 4*n^2+50*(a^2+b^2+c^2+e^2)+40*n*d <
      150*d*(x+y+z+t)+10*n*(a+b+c+e) := by
    linarith only [charge h₁ da dc hxt.1 hyz.2 hyz.1 hd upper,
      charge h₂ dc db hyz.1 hxt.1 hxt.2 hd upper,
      charge h₃ db de hxt.2 hyz.1 hyz.2 hd upper,
      charge h₄ de da hyz.2 hxt.2 hxt.1 hd upper]
  have hc : n^2+50*a*d < 50*(a*b+c*e+f*k) := by
    have he : a*b = a*(b-d)+a*d := by rw [← mul_add, Nat.sub_add_cancel db]
    linarith only [he, core₁]
  have he : n^2+50*c*d < 50*(a*b+c*e+f*k) := by
    have hm : c*e = c*(e-d)+c*d := by rw [← mul_add, Nat.sub_add_cancel de]
    linarith only [hm, core₂]
  exact algebra n d (x+y+z+t) a b c e f k o
    (by positivity) (by positivity) (by exact_mod_cast hd)
    (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast tot) (by exact_mod_cast sl) (by exact_mod_cast ab)
    (by exact_mod_cast ce) (by exact_mod_cast db) (by exact_mod_cast de)
    (by exact_mod_cast agg) (by exact_mod_cast hc) (by exact_mod_cast he)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private lemma countAll (n x y z t a b c e f k o : ℕ)
    (tot : x+y+z+t+a+b+c+e+f+k+o = n)
    (ab : b ≤ a) (ce : e ≤ c) (kf : k ≤ f) (eb : e ≤ b) (alpha : 5*(x+y+z+t) ≤ 2*n)
    (demand : Demand n x y z t a b c e f k o) : False := by
  rcases le_total (2*(x+y+z+t+e)) n with wall | wall
  · exact innerCase n x y z t a b c e f k o tot ab ce kf eb alpha wall demand
  let d := n/2 - (x+y+z+t)
  have half : x+y+z+t+d = n/2 := by unfold d; omega
  have de : d ≤ e := by omega
  refine outerCase n d x y z t a b c e f k o tot half wall ab ce eb de ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j X Y Z T hi hj hX hY hZ hT hcard
    have hh := demand X Z Y T i 0 j 0 0 0 0 (by omega) (by omega)
    simpa [cost] using hh
  · intro i j X Y Z T hi hj hX hY hZ hT hcard
    have hh := demand Y X T Z 0 j i 0 0 0 0 (by omega) (by omega)
    simpa [cost, add_comm, add_left_comm, add_assoc] using hh
  · intro i j X Y Z T hi hj hX hY hZ hT hcard
    have hh := demand T Y Z X 0 i 0 j 0 0 0 (by omega) (by omega)
    simpa [cost, add_comm, add_left_comm, add_assoc] using hh
  · intro i j X Y Z T hi hj hX hY hZ hT hcard
    have hh := demand Z T X Y j 0 0 i 0 0 0 (by omega) (by omega)
    simpa [cost, add_comm, add_left_comm, add_assoc] using hh
  · have hh := demand 0 0 0 0 a (b-d) c e f k o (by omega) (by omega)
    simp [cost] at hh
    exact lt_of_lt_of_le hh (by gcongr; exact min_le_right _ _)
  · have hh := demand 0 0 0 0 a b c (e-d) f k o (by omega) (by omega)
    simp [cost] at hh
    exact lt_of_lt_of_le hh (by gcongr; exact min_le_right _ _)

end PairedHalf

open PairedHalf Finset SimpleGraph

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem PairedHalf.sparse (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ)
 (f : V → Label k) (hf : ∀ v w, G.Adj v w → touch (f v) (f w)) :
 ∃ T : Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  classical
  have adj : ∀ v w, G.Adj v w → touch (f v) (f w) := hf
  obtain ⟨p, hp⟩ := makeTags G f adj
  by_contra bad
  have tot : cnt p 0 + cnt p 1 + cnt p 2 + cnt p 3 + cnt p 4 + cnt p 5 +
      cnt p 6 + cnt p 7 + cnt p 8 + cnt p 9 + cnt p 10 = Fintype.card V := by
    have h : ∑ i, cnt p i = Fintype.card V := by
      unfold cnt
      rw [sum_card_fiberwise_eq_card_filter]
      simp
    simpa [Fin.sum_univ_succ, add_assoc] using h
  obtain ⟨ab, ce, kf, eb⟩ := hp.2.2.2
  exact countAll _ _ _ _ _ _ _ _ _ _ _ _ tot ab ce kf eb
    (outerBound G f adj p hp bad) (boxes G p hp bad)
/- An integer coefficient checker can certify nonnegative quadratic inequalities on a simplex.
Arrays below use twice the symmetric polynomial matrix, avoiding any division in coefficient tests. -/
namespace H14Moment
open Finset
variable {n:ℕ}
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
abbrev Vec (n:ℕ):=Fin n→ℤ
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
abbrev Mat (n:ℕ):=Fin n→Fin n→ℤ
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
def lval (a:Vec n)(w:Fin n→ℝ):ℝ:=∑i,(a i:ℝ)*w i
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
def qval (A:Mat n)(w:Fin n→ℝ):ℝ:=∑i,∑j,(A i j:ℝ)*w i*w j
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
def out (a b:Vec n):Mat n:=fun i j=> a i*b j
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
def sym (a b:Vec n):Mat n:=fun i j=> a i*b j+a j*b i
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem valAdd (A B:Mat n)(w:Fin n→ℝ):
 qval (fun i j=> A i j+B i j) w=qval A w+qval B w:=by
 simp [qval,add_mul,sum_add_distrib]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem valScale (a:ℤ)(A:Mat n)(w:Fin n→ℝ):
 qval (fun i j=> a*A i j) w=(a:ℝ)*qval A w:=by
 simp only [qval,Int.cast_mul,Finset.mul_sum]
 apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem valOut (a b:Vec n)(w:Fin n→ℝ):qval (out a b) w=lval a w*lval b w:=by
 unfold qval out lval
 rw[Finset.sum_mul]
 apply sum_congr rfl;intro i _;rw[Finset.mul_sum];apply sum_congr rfl;intro j _;push_cast;ring
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem valSym (a b:Vec n)(w:Fin n→ℝ):
 qval (sym a b) w=2*lval a w*lval b w:=by
 have h:sym a b=fun i j=> out a b i j+out b a i j:=by funext i j;simp [out,sym,mul_comm]
 rw[h,valAdd,valOut,valOut];ring
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem valMono (A B:Mat n)(w:Fin n→ℝ)(h:∀i j,A i j≤ B i j)(hw:∀i,0≤ w i):
 qval A w≤ qval B w:=by
 apply sum_le_sum;intro i _;apply sum_le_sum;intro j _
 exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h i j) (hw i)) (hw j)
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
def lsum {K:Type} (t:List K)(g:K→Vec n):Vec n:=fun i=>(t.map (fun k=> g k i)).sum
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
def qsum {K:Type} (t:List K)(g:K→Mat n):Mat n:=fun i j=>(t.map (fun k=> g k i j)).sum
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem qsumEval {K:Type}(t:List K)(g:K→Mat n)(w:Fin n→ℝ):
 qval (qsum t g) w=(t.map fun k=> qval (g k) w).sum:=by
 induction t with
 | nil => simp [qsum,qval]
 | cons x t ih =>
   have h:qsum (x::t) g=fun i j=> g x i j+qsum t g i j:=by rfl
   rw[h,valAdd,ih];rfl
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem lsumEval {K:Type}(t:List K)(g:K→Vec n)(w:Fin n→ℝ):
 lval (lsum t g) w=(t.map fun k=> lval (g k) w).sum:=by
 induction t with
 | nil => simp [lsum,lval]
 | cons x t ih =>
   have h:lval (lsum (x::t) g) w=lval (g x) w+lval (lsum t g) w:=by
    simp [lsum,lval,add_mul,sum_add_distrib]
   rw[h,ih];rfl
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem capProof (D:ℕ)(d0:0< D)(S U:Vec n)(w:Fin n→ℝ)(hw:∀i,0≤ w i)
 (U0:0≤ lval U w)(h:∀i,2*((D:ℤ)*S i+U i)≤ D):
 2*lval S w ≤ ∑i,w i:=by
 have pt(i):2*((D:ℝ)*(S i:ℝ)+U i)*w i≤(D:ℝ)*w i:=by
  apply mul_le_mul_of_nonneg_right _ (hw i);exact_mod_cast h i
 have su:=sum_le_sum (s:=univ) (fun i _=> pt i)
 have eq: (∑i,2*((D:ℝ)*(S i:ℝ)+U i)*w i)=2*D*lval S w+2*lval U w:=by
  simp only [lval,mul_sum,←sum_add_distrib];apply sum_congr rfl;intro i _;ring
 rw[eq,←mul_sum] at su
 have pos:0<(D:ℝ):=by exact_mod_cast d0
 by_contra! bad;nlinarith [mul_pos pos (sub_pos.mpr bad)]
end H14Moment
namespace H14Moment
abbrev Wt (n:ℕ):=Fin n→ℝ
variable {n:ℕ}
abbrev totalW (w:Wt n):ℝ:=∑i,w i
end H14Moment
/- Real-weight transport along finite graph homomorphisms. Adjacencies at zero-mass
sites may be arbitrary; no regularity, surjectivity or positive-fibre assumption is needed. -/
namespace ErdosWeightedHom
open Finset H14Moment
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
abbrev Sol {n:ℕ}(A:Mat n)(w:Wt n):Prop:=∃x:Wt n,(∀i,0≤ x i ∧ x i≤ w i) ∧ totalW x=totalW w/2 ∧ 25*qval A x≤(totalW w)^2
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
def All {n:ℕ}(A:Mat n):Prop:=∀w:Wt n,(∀i,0≤ w i)→ Sol A w
variable {n m:ℕ}
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
def push(f:Fin n→Fin m)(w:Wt n)(t:Fin m):ℝ:=∑i,if f i=t then w i else 0
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem total(f:Fin n→Fin m)(w:Wt n):totalW (push f w)=totalW w:=by
 unfold totalW push;rw[sum_comm];simp
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem positive(f:Fin n→Fin m)(w:Wt n)(hw:∀i,0≤ w i)(t:Fin m):0≤ push f w t:=by
 apply sum_nonneg;intro i _;split <;> simp_all
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem gather(f:Fin n→Fin m)(u:Wt n)(v:Wt m):
 (∑i,u i*v (f i))=∑j,push f u j*v j:=by
 unfold push;simp_rw[sum_mul];rw[sum_comm]
 apply sum_congr rfl;intro i _
 simp only[ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem times(f:Fin n→Fin m)(w:Wt n)(v:Wt m)(j:Fin m):
 push f (fun i=> w i*v (f i)) j=push f w j*v j:=by
 unfold push;rw[sum_mul];apply sum_congr rfl;intro i _
 by_cases e:f i=j <;> simp[e]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem qpull(f:Fin n→Fin m)(B:Mat m)(x:Wt n):
 qval (fun i j=> B (f i) (f j)) x=qval B (push f x):=by
 calc
  _=∑i,x i*∑j,x j*(B (f i) (f j):ℝ):=by
    unfold qval;apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
  _=∑i,x i*∑s,push f x s*(B (f i) s:ℝ):=by
    apply sum_congr rfl;intro i _;rw[gather f x (fun s=>(B (f i) s:ℝ))]
  _=∑t,push f x t*∑s,push f x s*(B t s:ℝ):=gather f x (fun t=>∑s,push f x s*(B t s:ℝ))
  _=_:=by
    unfold qval;apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem transfer(A:Mat n)(B:Mat m)(f:Fin n→Fin m)(w:Wt n)(hw:∀i,0≤ w i)
 (morph:∀i j,w i≠0→w j≠0→A i j≤ B (f i) (f j))(good:Sol B (push f w)):Sol A w:=by
 classical
 obtain ⟨y,cap,sz,cost⟩:=good
 let u:=push f w
 let r:Wt m:=fun j=> if u j=0 then 0 else y j/u j
 have b(j):0≤ r j ∧ r j≤1:=by
  unfold r;split
  · norm_num
  · rename_i h;have pos:=lt_of_le_of_ne (positive f w hw j) (Ne.symm h)
    exact ⟨div_nonneg (cap j).1 pos.le,(div_le_one₀ pos).mpr (cap j).2⟩
 let x:Wt n:=fun i=> w i*r (f i)
 have xc(i):0≤ x i ∧ x i≤ w i:=⟨mul_nonneg (hw i) (b _).1,by simpa [x] using mul_le_mul_of_nonneg_left (b (f i)).2 (hw i)⟩
 have grouped:push f x=y:=by
   funext j;change push f (fun i=> w i*r (f i)) j=y j;rw[times]
   change u j*r j=y j
   by_cases z:u j=0
   · have yz:y j=0:=le_antisymm ((cap j).2.trans_eq z) (cap j).1
     simp[z,yz]
   · simp only[r,if_neg z];field_simp
 have sq:qval A x≤ qval (fun i j=> B (f i) (f j)) x:=by
  unfold qval;apply sum_le_sum;intro i _;apply sum_le_sum;intro j _
  by_cases h:w i=0
  · simp[x,h]
  by_cases k:w j=0
  · simp[x,k]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast morph i j h k) (xc i).1) (xc j).1
 rw[qpull f B x,grouped]at sq;rw[total]at sz cost
 refine ⟨x,xc,?_,by linarith⟩
 rw[←total f x,grouped,sz]
end ErdosWeightedHom
/- Lift a certificate valid for arbitrary finite integer clone multiplicities to
all real weights, even on the boundary of the simplex. Compactness is used only
for a finite closed box; no uniformity of the selected halves is assumed. -/
namespace ErdosWeightedDensity
open Set Filter Finset H14Moment ErdosWeightedHom
open scoped Topology
variable {n:ℕ}
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
def scale(c:ℝ)(w:Wt n):Wt n:=fun i=> c*w i
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem sumScale(c:ℝ)(w:Wt n):totalW (scale c w)=c*totalW w:=by simp [scale,totalW,mul_sum]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem qScale(A:Mat n)(c:ℝ)(w:Wt n):qval A (scale c w)=c^2*qval A w:=by
 unfold qval scale;rw[mul_sum];apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem dilate(A:Mat n)(w:Wt n)(c:ℝ)(hc:0≤ c)(h:Sol A w):Sol A (scale c w):=by
 obtain ⟨x,bd,sz,en⟩:=h
 refine ⟨scale c x,fun i=>⟨mul_nonneg hc (bd i).1,mul_le_mul_of_nonneg_left (bd i).2 hc⟩,?_,?_⟩
 · rw[sumScale,sumScale,sz];ring
 · rw[sumScale,qScale,mul_pow];calc
    _=c^2*(25*qval A x):=by ring
    _≤ _:=mul_le_mul_of_nonneg_left en (sq_nonneg c)
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem totalTend{u:ℕ→Wt n}{w:Wt n}(h:Tendsto u atTop (𝓝 w)):
 Tendsto (fun k=> totalW (u k)) atTop (𝓝 (totalW w)):=
 tendsto_finsetSum _ (fun i _=> tendsto_pi_nhds.mp h i)
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem qTend(A:Mat n){u:ℕ→Wt n}{w:Wt n}(h:Tendsto u atTop (𝓝 w)):
 Tendsto (fun k=> qval A (u k)) atTop (𝓝 (qval A w)):=by
 apply tendsto_finsetSum;intro i _;apply tendsto_finsetSum;intro j _
 exact (tendsto_const_nhds.mul (tendsto_pi_nhds.mp h i)).mul (tendsto_pi_nhds.mp h j)
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem closure(A:Mat n)(w:Wt n)(u:ℕ→Wt n)(h:Tendsto u atTop (𝓝 w))
 (bound:∀k i,u k i≤ w i)(sol:∀k,Sol A (u k)):Sol A w:=by
 classical
 choose x cap sz cost using sol
 have hx(k):x k∈Icc (0:Wt n) w:=⟨fun i=>(cap k i).1,fun i=>((cap k i).2.trans (bound k i))⟩
 obtain ⟨v,hv,φ,inc,lim⟩:=(isCompact_Icc (a:=(0:Wt n)) (b:=w)).tendsto_subseq hx
 have hu:=h.comp inc.tendsto_atTop
 refine ⟨v,fun i=>⟨hv.1 i,hv.2 i⟩,?_,?_⟩
 · apply tendsto_nhds_unique (totalTend lim)
   convert (totalTend hu).div_const 2 using 1
   funext k;exact sz (φ k)
 · apply le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul (qTend A lim)) ((totalTend hu).pow 2)
   intro k;exact cost (φ k)
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem fromInt(A:Mat n)(whole:∀b:Fin n→ℕ,Sol A (fun i=>(b i:ℝ))):All A:=by
 intro w hw
 let b(k:ℕ)(i:Fin n):ℕ:=⌊w i*(k:ℝ)⌋₊
 let u(k:ℕ):Wt n:=fun i=>(b k i:ℝ)/(k:ℝ)
 apply closure A w u
 · apply tendsto_pi_nhds.mpr;intro i
   exact (tendsto_nat_floor_mul_div_atTop (hw i)).comp tendsto_natCast_atTop_atTop
 · intro k i;by_cases hk:k=0
   · simp [hk,u,hw]
   · have kpos:0<(k:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hk
     exact (div_le_iff₀ kpos).mpr (Nat.floor_le (mul_nonneg (hw i) kpos.le))
 · intro k;have h:=dilate A _ (k:ℝ)⁻¹ (by positivity) (whole (b k))
   have eq:u k=scale (k:ℝ)⁻¹ (fun i=>(b k i:ℝ)):=by funext i;exact div_eq_inv_mul _ _
   rw[eq];exact h
end ErdosWeightedDensity
namespace ErdosCycleFrame
open Finset SimpleGraph
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma two_mul_induce_edgeSet_ncard {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S (fun u => #(S.filter (G.Adj u)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩
    exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩
    exact ⟨v, hv, hadj, rfl⟩


end ErdosCycleFrame
/- From an unweighted exact-half theorem on all integer blowups of one template
to the full closed-simplex weighted inequality. Zero and odd multiplicities are
allowed: double all fibres before asking for the finite half. -/
namespace ErdosWeightedBlowups
open Finset SimpleGraph H14Moment ErdosWeightedHom ErdosWeightedDensity
variable {n:ℕ}
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
abbrev Clones(b:Fin n→ℕ):=Σi:Fin n,Fin (b i)
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
def lump(b:Fin n→ℕ)(v:Clones b→ℝ):Wt n:=fun i=>∑j,v ⟨i,j⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem lumpMass(b:Fin n→ℕ)(v:Clones b→ℝ):totalW (lump b v)=∑j,v j:=(Fintype.sum_sigma v).symm
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem lumpQ(A:Mat n)(b:Fin n→ℕ)(v:Clones b→ℝ):
 qval A (lump b v)=∑i:Clones b,∑j:Clones b,(A i.1 j.1:ℝ)*v i*v j:=by
 rw[Fintype.sum_sigma];unfold qval lump
 apply sum_congr rfl;intro i _
 rw[sum_comm,Fintype.sum_sigma];apply sum_congr rfl;intro j _
 rw[Finset.mul_sum];apply sum_congr rfl;intro y _
 rw[Finset.mul_sum,Finset.sum_mul]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
def flag{V:Type}[DecidableEq V](S:Finset V)(i:V):ℝ:=if i∈S then 1 else 0
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem flagMass{V:Type}[DecidableEq V][Fintype V](S:Finset V):(∑u,flag S u)=(S.card:ℝ):=by simp[flag]
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem flagEdges{V:Type}[DecidableEq V][Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](S:Finset V):
 (∑u,∑v,if G.Adj u v then flag S u*flag S v else 0)=2*((G.induce (S:Set V)).edgeSet.ncard:ℝ):=by
 classical
 have eq:=ErdosCycleFrame.two_mul_induce_edgeSet_ncard G S
 rw[←Nat.cast_ofNat (R:=ℝ) (n:=2),←Nat.cast_mul,eq,Nat.cast_sum]
 simp only[flag]
 have item(u v:V):(if G.Adj u v then (if u∈S then (1:ℝ)else 0)*(if v∈S then (1:ℝ)else 0) else 0)=
  if u∈S then (if v∈S then if G.Adj u v then (1:ℝ) else 0 else 0) else 0:=by split_ifs <;> norm_num
 simp_rw[item];simp
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
def Atom(S:SimpleGraph (Fin n))[DecidableRel S.Adj]:Mat n:=fun i j=> if S.Adj i j then 1 else 0
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
abbrev cloneGraph(S:SimpleGraph (Fin n))(b:Fin n→ℕ):SimpleGraph (Clones b):=S.comap Sigma.fst
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
def Exact {V:Type}[Fintype V](G:SimpleGraph V):Prop:=∃S:Finset V,S.card=Fintype.card V/2 ∧
 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem realOfFinite(S:SimpleGraph (Fin n))[DecidableRel S.Adj]
 (finite:∀b:Fin n→ℕ, Exact (cloneGraph S b)):All (Atom S):=by
 classical
 apply fromInt;intro a
 let b:Fin n→ℕ:=fun i=>2*a i
 let G:=cloneGraph S b
 obtain ⟨T,sz,cost⟩:=finite b
 have cnt:Fintype.card (Clones b)=2*∑i,a i:=by simp [Clones,b,Fintype.card_sigma,mul_sum]
 have nreal:(Fintype.card (Clones b):ℝ)=2*totalW (fun i=>(a i:ℝ)):=by rw[cnt];simp [totalW]
 let z:=lump b (flag T)
 have zz:Sol (Atom S) (scale 2 (fun i=>(a i:ℝ))):=by
   refine ⟨z,fun i=>⟨?_,?_⟩,?_,?_⟩
   · apply sum_nonneg;intro j _;unfold flag;split <;> norm_num
   · calc
       _≤∑_j:Fin (b i),(1:ℝ):=by apply sum_le_sum;intro j _;unfold flag;split <;> norm_num
       _=_:=by simp [scale,b]
   · rw[sumScale];change totalW (lump b (flag T))=_;rw[lumpMass,flagMass]
     rw[cnt]at sz;rw[Nat.mul_div_cancel_left _ (by decide :0<2)]at sz
     rw[sz,Nat.cast_sum];change _=2*(∑i,(a i:ℝ))/2;ring
   · change 25*qval _ (lump b (flag T))≤_;rw[lumpQ,sumScale,←nreal]
     have e:∀i j:Clones b,(Atom S i.1 j.1:ℝ)*flag T i*flag T j=(if G.Adj i j then flag T i*flag T j else 0):=by
       intro i j;by_cases t:S.Adj i.1 j.1 <;> simp [G,SimpleGraph.comap,Atom,t]
     simp_rw[e];rw[flagEdges];have e':50*((G.induce (T:Set (Clones b))).edgeSet.ncard:ℝ)≤(Fintype.card (Clones b):ℝ)^2:=by exact_mod_cast cost
     linarith
 have eq:scale (1/2) (scale 2 (fun i=>(a i:ℝ)))=fun i=>(a i:ℝ):=by funext i;unfold scale;ring
 exact eq ▸ dilate (Atom S) _ _ (by norm_num) zz
end ErdosWeightedBlowups

namespace PairedConcrete29
open Finset SimpleGraph H14Moment ErdosWeightedHom ErdosWeightedBlowups PairedHalf
def masks : Array ℕ := #[32640,10884,21762,6544,26120,1984,30752,43,45,51,53,75,77,83,85]
def adj (i j:Fin 16):Prop := ((masks[i.val]?).getD 0).testBit j.val = true
instance decAdj (i j:Fin 16):Decidable (adj i j):=by unfold adj;infer_instance
def host : SimpleGraph (Fin 16) where
 Adj:=adj
 symm:=⟨by exact (by decide +kernel : ∀i j:Fin 16,adj i j→adj j i)⟩
 loopless:=⟨by exact (by decide +kernel : ∀i:Fin 16,¬adj i i)⟩
instance : DecidableRel host.Adj:=fun i j=> inferInstanceAs (Decidable (adj i j))
def label (i:Fin 16):Label 3:=
 if i.val=0∨i.val=15 then .inl none
 else if i.val≤6 then .inl (some (Fin.ofNat 3 ((i.val-1)/2),decide (i.val%2=0)))
 else .inr (fun j=>((masks[i.val]?).getD 0).testBit (2+2*j.val))
instance decTouch {k:ℕ}(u v:Label k):Decidable (touch u v):=by
  rcases u with ( _ | ⟨i,s⟩ ) | e <;> rcases v with ( _ | ⟨j,t⟩ ) | f <;> simp only[touch] <;> infer_instance
theorem edgeMap : ∀i j:Fin 16,host.Adj i j→touch (label i) (label j):=by decide +kernel
theorem all : All (Atom host):=by
 apply realOfFinite;intro b
 exact PairedHalf.sparse (Clones b) (cloneGraph host b) 3 (fun v=> label v.1) (fun u v h=> edgeMap u.1 v.1 h)
theorem weighted (w:Fin 16→ℝ)(non:∀i,0≤ w i)(mass:(∑i,w i)=1):
 ∃s:Fin 16→ℝ,(∀i,0≤ s i∧s i≤ w i)∧(∑i,s i)=1/2∧
 25*(∑i:Fin 16,∑j:Fin 16,if adj i j then s i*s j else 0)≤1:=by
 obtain ⟨s,bd,sz,cost⟩:=all w non
 have hq:qval (Atom host) s=∑i:Fin 16,∑j:Fin 16,if adj i j then s i*s j else 0:=by
  unfold qval;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  by_cases h:adj i j
  · have hh:host.Adj i j:=h
    simp [Atom,hh,h]
  · have hh:¬host.Adj i j:=h
    simp [Atom,hh,h]
 have ht:totalW w=1:=mass
 rw[ht]at sz cost;rw[hq]at cost
 exact ⟨s,bd,sz,by simpa using cost⟩
end PairedConcrete29
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H4_R1.H4 := by
 intro a w nn pos upper atom gain cut edit pent
 let A := fun i j:Fin 16=>(2291629611410712814847153949808441924564025263737688751365265255858048:ℕ).testBit (16*i.val+j.val)
 have sol:=PairedConcrete29.all w nn
 obtain ⟨s,bd,sz,pay⟩:=sol
 refine ⟨s,bd,sz,?_⟩
 have eq:∀i j:Fin 16,A i j=true↔PairedConcrete29.adj i j:=by
  change ∀i j:Fin 16,(2291629611410712814847153949808441924564025263737688751365265255858048:ℕ).testBit (16*i.val+j.val)=true↔PairedConcrete29.adj i j
  decide +kernel
 have hq:H14Moment.qval (ErdosWeightedBlowups.Atom PairedConcrete29.host) s=∑i:Fin 16,∑j:Fin 16,if A i j then s i*s j else 0:=by
  unfold H14Moment.qval
  apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _
  by_cases h:A i j=true
  · have hh:PairedConcrete29.host.Adj i j:=(eq i j).mp h
    simp [ErdosWeightedBlowups.Atom,hh,h]
  · have hh:¬PairedConcrete29.host.Adj i j:=fun ht=>h ((eq i j).mpr ht)
    simp [ErdosWeightedBlowups.Atom,hh,h]
 rwa[hq]at pay
