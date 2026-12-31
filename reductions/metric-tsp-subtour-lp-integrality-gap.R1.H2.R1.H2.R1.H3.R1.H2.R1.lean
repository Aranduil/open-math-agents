import OMAReductions.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1_H3_R1

/-!
# Tight triangular integer tests for the symmetric subtour LP

-- Credit: @iKzN with OpenAI Codex
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402539
-- Source: https://www.math.uwaterloo.ca/tsp/methods/papers/donet.pdf
-- Source: https://arxiv.org/abs/1612.06760

Use the classical tight triangular normalization of Naddef and Rinaldi,
also viewed as one step of metric trimming before identifying zero distances.
The integer version doubles costs first. All triangle perimeters then
stay even. Degree constraints yield an exact objective identity, so a
strict counterexample survives even after lowering the tour threshold.
H1 forces the diameter to be strictly below 3/8 of that new threshold.

We keep the same vertices, fractional vector and tight cut. The cost
scale cap uses the ambient dimension because trimming can introduce
new cost values. The remaining all-orders comparison H2 is open.
-/
namespace OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1_H3_R1_H2_R1

open Finset OMA.S_metric_tsp_subtour_lp_integrality_gap

private lemma tourStars {n : ℕ} (a : Fin n → ℕ) (g : Sym2 (Fin n) → ℕ)
    (hg : ∀ u v : Fin n, u ≠ v → g s(u,v) = a u + a v)
    {i : Fin n} {p : (⊤ : SimpleGraph (Fin n)).Walk i i} (hp : p.IsHamiltonianCycle) :
    ∑ e ∈ p.edges.toFinset, g e = 2 * ∑ v, a v := by
  have aux {u v : Fin n} (q : (⊤ : SimpleGraph (Fin n)).Walk u v) :
      (q.edges.map g).sum + a v = a u + 2 * (q.support.tail.map a).sum := by
    induction q with
    | nil => simp
    | @cons u w v h q ih =>
      have hq : (q.support.map a).sum = a w + (q.support.tail.map a).sum := by
        conv => lhs; rw [← q.cons_tail_support]
        rw [List.map_cons, List.sum_cons]
      simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.support_cons, List.tail_cons,
        List.map_cons, List.sum_cons, hg _ _ h.ne, hq]
      omega
  have hall : p.support.tail.toFinset = univ := by
    ext v
    refine ⟨fun _ => mem_univ _,fun _ => List.mem_toFinset.mpr ?_⟩
    rw [← p.support_tail_of_not_nil hp.not_nil]
    exact hp.isHamiltonian_tail.mem_support v
  rw [List.sum_toFinset _ hp.isCycle.isTrail.edges_nodup, ← hall,
    List.sum_toFinset _ hp.isCycle.support_nodup]
  change (p.edges.map g).sum = 2 * (p.support.tail.map a).sum
  have := aux p
  omega

private lemma lpStars {n d : ℕ} (a : Fin n → ℕ) (x : Sym2 (Fin n) → ℕ)
    (deg : ∀ v, ∑ e ∈ cut n {v}, x e = 2 * d) :
    (∑ e ∈ completeEdges n, (∑ v ∈ univ.filter (fun v => v ∈ e), a v) * x e) =
      2 * d * ∑ v, a v := by
  simp only [sum_filter, sum_mul, ite_mul, zero_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_comm (2 * d), ← deg v, cut, sum_filter, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [filter_singleton]
  by_cases h : v ∈ e <;> simp [h]

private lemma existsThird {n : ℕ} (hn : 6 ≤ n) (u v : Fin n) :
    ∃ z, z ≠ u ∧ z ≠ v := by
  have h : 1 < ((univ : Finset (Fin n)).erase u).card := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  obtain ⟨z,hz,hv⟩ := exists_mem_ne h v
  exact ⟨z,(mem_erase.mp hz).1,hv⟩

private lemma tightCosts {n : ℕ} (hn : 6 ≤ n) (c : Sym2 (Fin n) → ℕ)
    (ht : ∀ u v w : Fin n, u ≠ v → v ≠ w → u ≠ w → c s(u, w) ≤ c s(u, v) + c s(v, w)) :
    ∃ a : Fin n → ℕ,
      (∀ u v w : Fin n, u ≠ v → v ≠ w → u ≠ w →
        a v + c s(u,w) ≤ c s(u,v) + c s(v,w)) ∧
      (∀ v : Fin n, ∃ u w, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧
        a v + c s(u,w) = c s(u,v) + c s(v,w)) := by
  let L (v : Fin n) := (univ : Finset (Fin n × Fin n)).filter fun p =>
    p.1 ≠ v ∧ v ≠ p.2 ∧ p.1 ≠ p.2
  let cost (v : Fin n) (p : Fin n × Fin n) :=
    c s(p.1,v) + c s(v,p.2) - c s(p.1,p.2)
  have ex (v : Fin n) : (L v).Nonempty := by
    obtain ⟨u,hu,_⟩ := existsThird hn v v
    obtain ⟨w,hw,hw'⟩ := existsThird hn v u
    exact ⟨(u,w),mem_filter.mpr ⟨mem_univ _,hu,hw.symm,hw'.symm⟩⟩
  choose p hp hmin using fun v => exists_min_image (L v) (cost v) (ex v)
  refine ⟨fun v => cost v (p v), ?_, ?_⟩
  · intro u v w huv hvw huw
    have le := hmin v (u,w) (mem_filter.mpr ⟨mem_univ _,huv,hvw,huw⟩)
    exact (Nat.add_le_add_right le _).trans_eq (Nat.sub_add_cancel (ht u v w huv hvw huw))
  · intro v
    obtain ⟨h,k,l⟩ := (mem_filter.mp (hp v)).2
    exact ⟨(p v).1, (p v).2, h, k, l, Nat.sub_add_cancel (ht _ _ _ h k l)⟩

/-- Cut capacities bound the diameter by a discrete layer argument. -/
def H1 : Prop :=
  ∀ n d : ℕ, ∀ x c : Sym2 (Fin n) → ℕ,
    (∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → 2 * d ≤ ∑ e ∈ cut n A, x e) →
    (∀ e ∉ completeEdges n, c e = 0) →
    (∀ u v w : Fin n, u ≠ v → v ≠ w → u ≠ w → c s(u, w) ≤ c s(u, v) + c s(v, w)) →
    ∀ e, 2 * d * c e ≤ ∑ f ∈ completeEdges n, c f * x f

/-- Only tight triangular costs with even perimeters and bounded diameter. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ d b : ℕ, 3 ≤ d → 1 ≤ b → ∀ x c : Sym2 (Fin n) → ℕ,
    let F (A : Finset (Sym2 (Fin n))) := A.filter fun e => 0 < x e ∧ x e < d
    let I (S : Finset (Fin n)) := (completeEdges n).filter fun e =>
      (S.filter fun v => v ∈ e).card = 2
    let r := ((univ.image fun i => min (x i) (d - x i)).erase 0).card
    d ≤ (max 1 (univ.sup fun S => (F (cut n S)).card)) ^ r →
    b ≤ n ^ Fintype.card (Sym2 (Fin n)) →
    (∀ e, x e ≤ d) → (∀ e ∉ completeEdges n, x e = 0) →
    (∀ v, ∑ e ∈ cut n {v}, x e = 2 * d) →
    (∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → 2 * d ≤ ∑ e ∈ cut n A, x e) →
    (∃ e ∈ completeEdges n, 0 < x e ∧ x e < d ∧ 2 * x e ≠ d) →
    (∀ e, 4 * c e < 3 * b) → (∀ e ∉ completeEdges n, c e = 0) →
    (∀ u v w : Fin n, u ≠ v → v ≠ w → u ≠ w →
      c s(u, w) ≤ c s(u, v) + c s(v, w) ∧ (c s(u, w) + c s(u, v) + c s(v, w)) % 2 = 0) →
    (∀ v : Fin n, ∃ u w, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ c s(u, w) = c s(u, v) + c s(v, w)) →
    (∀ T : Finset (Sym2 (Fin n)),
      (∃ (a : Fin n) (p : (⊤ : SimpleGraph (Fin n)).Walk a a),
        p.IsHamiltonianCycle ∧ T = p.edges.toFinset) → 2 * b ≤ ∑ e ∈ T, c e) →
    ∀ S : Finset (Fin n), 3 ≤ S.card → 3 ≤ Sᶜ.card →
      (∑ e ∈ cut n S, x e) = 2 * d →
      2 ≤ (F (I S)).card → 2 ≤ (F (cut n S)).card → 2 ≤ (F (I Sᶜ)).card →
      3 * d * b ≤ 2 * ∑ e ∈ completeEdges n, c e * x e

theorem main : H1 → H2 → OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro diam test n hn d b hd _ x c F I r dx bc xb xz deg cuts frac _ cz tri tour
    S hs ht hcut f₁ f₂ f₃
  obtain ⟨a, lower, att⟩ := tightCosts hn c tri
  let g (e : Sym2 (Fin n)) := ∑ v ∈ univ.filter (fun v => v ∈ e), a v
  let y (e : Sym2 (Fin n)) := 2 * c e - g e
  have pair (u v : Fin n) (h : u ≠ v) : g s(u,v) = a u + a v := by
    unfold g
    rw [show (univ.filter fun z => z ∈ s(u,v)) = {u,v} by
      ext z
      simp [Sym2.mem_iff]]
    exact sum_pair h
  have eq (u v : Fin n) (h : u ≠ v) :
      y s(u,v) + (a u + a v) = 2 * c s(u,v) := by
    unfold y
    rw [pair _ _ h]
    apply Nat.sub_add_cancel
    obtain ⟨w, hwu, hwv⟩ := existsThird hn u v
    have hu := lower w u v hwu h hwv
    have hv := lower w v u hwv h.symm hwu
    rw [Sym2.eq_swap (a := v) (b := u)] at hv
    omega
  have edge (e) (he : e ∈ completeEdges n) : y e + g e = 2 * c e := by
    induction e using Sym2.inductionOn with
    | _ u v =>
      have h := (SimpleGraph.top_adj u v).mp (SimpleGraph.mem_edgeFinset.mp he)
      rw [pair u v h, eq u v h]
  have yz (e) (he : e ∉ completeEdges n) : y e = 0 := by simp [y, cz _ he]
  have yt (u v w : Fin n) (h : u ≠ v) (k : v ≠ w) (l : u ≠ w) :
      y s(u,w) ≤ y s(u,v) + y s(v,w) ∧ (y s(u,w) + y s(u,v) + y s(v,w)) % 2 = 0 := by
    have := lower u v w h k l
    have h₁ := eq u v h
    have h₂ := eq v w k
    have h₃ := eq u w l
    omega
  have tight (v : Fin n) : ∃ u w, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧
      y s(u,w) = y s(u,v) + y s(v,w) := by
    obtain ⟨u,w,h,k,l,he⟩ := att v
    refine ⟨u,w,h,k,l,?_⟩
    have h₁ := eq u v h
    have h₂ := eq v w k
    have h₃ := eq u w l
    omega
  let A := ∑ v, a v
  have obj : (∑ e ∈ completeEdges n, y e * x e) + 2 * d * A =
      2 * ∑ e ∈ completeEdges n, c e * x e := by
    rw [show 2 * d * A = ∑ e ∈ completeEdges n, g e * x e from (lpStars a x deg).symm,
      ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun e he => ?_
    rw [← add_mul, edge _ he, mul_assoc]
  have tours (T : Finset (Sym2 (Fin n)))
      (hT : ∃ (i : Fin n) (p : (⊤ : SimpleGraph (Fin n)).Walk i i),
        p.IsHamiltonianCycle ∧ T = p.edges.toFinset) :
      2 * (b - A) ≤ ∑ e ∈ T, y e := by
    have lb := tour T hT
    obtain ⟨i,p,hp,rfl⟩ := hT
    have cost : (∑ e ∈ p.edges.toFinset, y e) + 2 * A =
        2 * ∑ e ∈ p.edges.toFinset, c e := by
      rw [show 2 * A = ∑ e ∈ p.edges.toFinset, g e from (tourStars a g pair hp).symm,
        ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun e he =>
        edge e (SimpleGraph.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he)))
    omega
  by_contra! hbad
  have pos : A < b := by
    by_contra! le
    have := Nat.mul_le_mul_left d le
    nlinarith only [this, obj, hbad, Nat.zero_le (d * b),
      Nat.zero_le (∑ e ∈ completeEdges n, y e * x e)]
  have split : b - A + A = b := Nat.sub_add_cancel pos.le
  have small : 2 * (∑ e ∈ completeEdges n, y e * x e) < 3 * d * (b - A) := by
    nlinarith only [obj, hbad, congrArg (fun z => d * z) split, Nat.zero_le (d * A)]
  have short (e) : 4 * y e < 3 * (b - A) := by
    have le := diam n d x y cuts yz (fun u v w h k l => (yt u v w h k l).1) e
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le d)
    nlinarith only [le, small]
  have cap : b - A ≤ n ^ Fintype.card (Sym2 (Fin n)) := by
    refine (Nat.sub_le b A).trans (bc.trans (Nat.pow_le_pow_right (by omega) ?_))
    exact card_erase_le.trans (card_image_le.trans (le_of_eq card_univ))
  exact (not_le_of_gt small) (test n hn d (b - A) hd (by omega) x y dx cap xb xz deg cuts
    frac short yz yt tight tours S hs ht hcut f₁ f₂ f₃)

end OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1_H3_R1_H2_R1
