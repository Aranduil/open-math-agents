import OMAStatements.S_mo_283411_c2
import Mathlib

namespace OMA.P_mo_283411_c2
open OMA.S_mo_283411_c2

variable {X : Type*}

/-- A bound for the constants of a constraint. -/
def mx : Constraint X → ℕ
  | .top => 0
  | .le _ c => c
  | .ge _ c => c
  | .not g => mx g
  | .and g h => mx g + mx h

/-- The finite data that determine the region of a valuation. -/
def key (M : ℕ) (v : X → NNReal) :
    (X → Fin (M + 1) → Prop × Prop) × (X → X → Fin (M + 1) → Fin (M + 1) → Prop) :=
  (fun x c => ((c.1 : ℝ) ≤ v x, (v x : ℝ) ≤ c.1),
    fun x y c d => (v x : ℝ) ≤ M ∧ (v y : ℝ) ≤ M ∧ (c.1 : ℝ) - v x ≤ d.1 - v y)

/-- Equal keys give the same position with respect to the integers up to `M`. -/
lemma thr {M : ℕ} {v w : X → NNReal} (h : key M v = key M w) (x : X) (n : ℤ) (hn : n ≤ M) :
    ((n : ℝ) ≤ v x ↔ (n : ℝ) ≤ w x) ∧ ((v x : ℝ) ≤ n ↔ (w x : ℝ) ≤ n) := by
  rcases lt_or_ge n 0 with h0 | h0
  · have : (n : ℝ) < 0 := mod_cast h0
    constructor <;> constructor <;> intro <;> linarith [(v x).coe_nonneg, (w x).coe_nonneg]
  lift n to ℕ using h0
  push_cast
  exact (Prod.mk.inj (congr_fun₂ (congrArg Prod.fst h) x ⟨n, by omega⟩)).imp iff_of_eq iff_of_eq

lemma sat {M : ℕ} {v w : X → NNReal} (h : key M v = key M w) :
    ∀ g : Constraint X, mx g ≤ M → (g.Sat v ↔ g.Sat w)
  | .top, _ => Iff.rfl
  | .le x c, hg => mod_cast (thr h x c (mod_cast hg)).2
  | .ge x c, hg => mod_cast (thr h x c (mod_cast hg)).1
  | .not g, hg => not_congr (sat h g hg)
  | .and g k, hg => and_congr (sat h g (le_of_add_le_left hg)) (sat h k (le_of_add_le_right hg))

/-- Resetting clocks preserves the key. -/
lemma key_reset {M : ℕ} {v w : X → NNReal} (h : key M v = key M w) (r : Set X) :
    key M (resetClocks r v) = key M (resetClocks r w) := by
  classical
  refine Prod.ext ?_ ?_
  · funext x c
    by_cases hx : x ∈ r
    · simp [key, resetClocks, hx]
    · simpa [key, resetClocks, hx] using congrArg (fun k => k.1 x c) h
  · funext x y c d
    refine propext ?_
    have hx' := (thr h x M le_rfl).2
    have hy' := (thr h y M le_rfl).2
    by_cases hx : x ∈ r <;> by_cases hy : y ∈ r <;> simp [key, resetClocks, hx, hy]
    · have h1 := (thr h y (d.1 - c.1) (by omega)).2
      push_cast at h1 hy'
      exact and_congr hy' ⟨fun _ => by linarith [h1.1 (by linarith)], fun _ => by linarith [h1.2 (by linarith)]⟩
    · have h1 := (thr h x (c.1 - d.1) (by omega)).1
      push_cast at h1 hx'
      exact and_congr hx' ⟨fun _ => by linarith [h1.1 (by linarith)], fun _ => by linarith [h1.2 (by linarith)]⟩
    · have := iff_of_eq (congrArg (fun k => k.2 x y c d) h)
      simpa [key] using this

/-- A new point can be placed among finitely many reals as `t` among others ordered in the same way. -/
lemma place {P : Type*} [Finite P] (a b : P → ℝ) (hab : ∀ p q, cmp (a p) (a q) = cmp (b p) (b q))
    (t : ℝ) : ∃ t', ∀ p q : Option P,
      cmp (p.elim t a) (q.elim t a) = cmp (p.elim t' b) (q.elim t' b) := by
  have := Fintype.ofFinite P
  obtain ⟨t', h⟩ := Order.PartialIso.exists_across (β := ℝ)
    ⟨Finset.univ.image fun p => (a p, b p), by simpa using hab⟩ t
  have h' := fun p => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))
  refine ⟨t', ?_⟩
  rintro (_ | p) (_ | q)
  exacts [by simp, cmp_eq_cmp_symm.1 (h' q), h' p, hab p q]

/-- Every delay from `v` is matched by a delay from `w`, with matching times in between. -/
lemma delay [Finite X] {M : ℕ} {v w : X → NNReal} (h : key M v = key M w) (t : NNReal) :
    ∃ t' : NNReal, key M (fun x => v x + t) = key M (fun x => w x + t') ∧
      ∀ u' ≤ t', ∃ u ≤ t, key M (fun x => v x + u) = key M (fun x => w x + u') := by
  let a : Option ({x : X // (v x : ℝ) ≤ M} × Fin (M + 1)) → ℝ := fun p => p.elim 0 fun z => z.2.1 - v z.1
  let b : Option ({x : X // (v x : ℝ) ≤ M} × Fin (M + 1)) → ℝ := fun p => p.elim 0 fun z => z.2.1 - w z.1
  have hab : ∀ p q, a p ≤ a q ↔ b p ≤ b q := by
    rintro (_ | ⟨⟨x, hx⟩, c⟩) (_ | ⟨⟨y, hy⟩, d⟩)
    · rfl
    · simpa [a, b] using (thr h y d.1 (by omega)).2
    · simpa [a, b] using (thr h x c.1 (by omega)).1
    · have hx' := (thr h x M le_rfl).2.1 (mod_cast hx)
      have hy' := (thr h y M le_rfl).2.1 (mod_cast hy)
      push_cast at hx' hy'
      have := iff_of_eq (congrArg (fun k => k.2 x y c d) h)
      simpa [key, a, b, hx, hy, hx', hy'] using this
  have use : ∀ s s' : NNReal, (∀ p, cmp (a p) s = cmp (b p) s') →
      key M (fun x => v x + s) = key M (fun x => w x + s') := by
    intro s s' hs
    have H : ∀ x (n : ℕ), n ≤ M → ((n : ℝ) ≤ v x + s ↔ (n : ℝ) ≤ w x + s') ∧
        ((v x : ℝ) + s ≤ n ↔ (w x : ℝ) + s' ≤ n) := by
      intro x n hn
      have : (n : ℝ) ≤ M := mod_cast hn
      by_cases hx : (v x : ℝ) ≤ M
      · have p := hs (some (⟨x, hx⟩, ⟨n, by omega⟩))
        have p1 := le_iff_le_of_cmp_eq_cmp p
        have p2 := le_iff_le_of_cmp_eq_cmp (cmp_eq_cmp_symm.1 p)
        simp only [a, b, Option.elim, sub_le_iff_le_add', le_sub_iff_add_le'] at p1 p2
        exact ⟨p1, p2⟩
      · have hx' : ¬ (w x : ℝ) ≤ M := mod_cast mt (thr h x M le_rfl).2.2 (mod_cast hx)
        push Not at hx hx'
        constructor <;> constructor <;> intro <;> linarith [s.coe_nonneg, s'.coe_nonneg]
    refine Prod.ext ?_ ?_
    · funext x c
      have := H x c.1 (by omega)
      simp [key, this]
    · funext x y c d
      have hx := (H x M le_rfl).2
      have hy := (H y M le_rfl).2
      simp only [key, NNReal.coe_add, ← sub_sub, sub_le_sub_iff_right, hx, hy]
      refine propext (and_congr_right fun h1 => and_congr_right fun h2 => ?_)
      exact hab (some (⟨x, by linarith [hx.2 h1, s.coe_nonneg]⟩, c))
        (some (⟨y, by linarith [hy.2 h2, s.coe_nonneg]⟩, d))
  obtain ⟨t', ht⟩ := place a b (fun p q => by simp only [cmp, cmpUsing, lt_iff_not_ge, hab]) t
  have h0 : 0 ≤ t' := (le_iff_le_of_cmp_eq_cmp (ht (some none) none)).1 t.2
  refine ⟨⟨t', h0⟩, use _ _ fun p => ht (some p) none, fun u' hu' => ?_⟩
  obtain ⟨u, hu⟩ := place (fun p => p.elim t' b) (fun p => p.elim t a) (fun p q => (ht p q).symm) u'
  have hp := fun p => (hu (some (some p)) none).symm
  refine ⟨⟨u, (le_iff_le_of_cmp_eq_cmp (hp none)).2 u'.2⟩, ?_, use _ _ hp⟩
  exact (le_iff_le_of_cmp_eq_cmp (hu none (some none))).1 hu'

end OMA.P_mo_283411_c2

open OMA.S_mo_283411_c2 OMA.P_mo_283411_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_283411_c2.main := by
  intro Q X _ _ A a hfin
  have := A.finite_edges.to_subtype
  obtain ⟨M, hM⟩ := Finite.exists_le (Sum.elim (fun q => mx (A.inv q)) fun e : A.edges => mx e.1.guard)
  have hinv : ∀ q, mx (A.inv q) ≤ M := fun q => hM (.inl q)
  let κ := fun c : Q × (X → NNReal) => (c.1, key M c.2)
  have sim : ∀ c d c', κ c = κ c' → Step A c d → ∃ d', Step A c' d' ∧ κ d = κ d' := by
    rintro c d c' hc ⟨e, he, h1, h2, t, h3, h4, h5, h6⟩
    obtain ⟨hq, hR⟩ := Prod.ext_iff.1 hc
    obtain ⟨t', ht', hu⟩ := delay hR t
    have hg : mx e.guard ≤ M := hM (.inr ⟨e, he⟩)
    have hb : key M d.2 = key M (resetClocks e.reset fun x => c'.2 x + t') := h5 ▸ key_reset ht' _
    refine ⟨(d.1, resetClocks e.reset fun x => c'.2 x + t'), ⟨e, he, h1.trans hq, h2, t',
      fun u' hu' => ?_, (sat ht' _ hg).1 h4, rfl, (sat hb _ (hinv _)).1 h6⟩, Prod.ext rfl hb⟩
    obtain ⟨u, hut, hR'⟩ := hu u' hu'
    exact hq ▸ (sat hR' _ (hinv _)).1 (h3 u hut)
  have hB : ∀ n, HasRun A a n → n ≤ Nat.card (Set.range κ) := by
    rintro n ⟨r, h0, hr⟩
    by_contra! hn
    obtain ⟨i, j, hij, h⟩ : ∃ i j : Fin (Nat.card (Set.range κ) + 1), i < j ∧ κ (r i) = κ (r j) := by
      by_contra! h
      have := Nat.card_le_card_of_injective _ (Function.Injective.of_lt_imp_ne
        (f := fun i : Fin (Nat.card (Set.range κ) + 1) => Set.rangeFactorization κ (r i))
        fun i j hij e => h i j hij (congrArg Subtype.val e))
      rw [Nat.card_fin] at this
      omega
    let T := {c // ∃ k < j.1, κ c = κ (r k)}
    have next : ∀ c : T, ∃ d : T, Step A c.1 d.1 := by
      rintro ⟨c, k, hk, hc⟩
      obtain ⟨d, hd, hκ⟩ := sim (r k) (r (k + 1)) c hc.symm (hr k ((hk.trans_le j.is_le).trans hn))
      rcases (Nat.succ_le_of_lt hk).lt_or_eq with h' | h'
      · exact ⟨⟨d, k + 1, h', hκ.symm⟩, hd⟩
      · exact ⟨⟨d, i, hij, by rw [← hκ, h, ← h']⟩, hd⟩
    choose F hF using next
    let s : T := Subtype.mk a ⟨0, (Nat.zero_le _).trans_lt hij, h0 ▸ rfl⟩
    exact hfin ⟨fun m => (F^[m] s).1, rfl, fun m => by
      simp only [Function.iterate_succ_apply']; exact hF _⟩
  have hne : {n | HasRun A a n}.Nonempty := ⟨0, fun _ => a, rfl, by omega⟩
  exact ⟨_, Nat.sSup_mem hne ⟨_, hB⟩, fun n => le_csSup ⟨_, hB⟩⟩
