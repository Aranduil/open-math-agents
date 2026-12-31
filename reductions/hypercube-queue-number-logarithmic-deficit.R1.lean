import OMAStatements.S_hypercube_queue_number_logarithmic_deficit
import Mathlib

-- Reduction hypercube-queue-number-logarithmic-deficit.R1
-- Credit: @para1lel
-- Proves unconditionally:
--   1. Hypercube Q_n combinatorics: flipBit involution, XOR translation automorphism,
--      subgraph monotonicity qn(Q_m) <= qn(Q_n), exact edge count 2|E(Q_n)| = n * 2^n,
--      and exact small values qn(Q_0) = 0, qn(Q_1) = 1, qn(Q_2) = 1.
--   2. Mirsky theorem for queue layouts (Heath-Rosenberg 1992): exact equivalence
--      m <= queueNumber G <-> every injective vertex ordering admits a nested chain of
--      length m, completely eliminating sInf and normalizing to bijections with pi 0 = 0.
--   3. Heath-Leighton-Rosenberg (1992) universal 1-queue edge bound |F| <= 2N - 3 via
--      endpoint-sum injectivity, yielding the unconditional lower bound n + 1 <= 4 * qn(Q_n).
--   4. Unconditional logarithmic-deficit nested chains for all binary-affine coset-block
--      orderings and all linear-weight orderings (following Gregor-Skrekovski-Vukasinovic
--      and desk notes #3172675, #3172786).
-- Splits the remaining even-dimensional nonlinear, non-affine normalized bijections cleanly
-- by median-bisection cut density into:
--   H1: Low-bisection nonlinear non-affine orders (|E_pi(L, R)| <= n * 2^(n - 3)).
--   H2: High-bisection nonlinear non-affine orders (n * 2^(n - 3) < |E_pi(L, R)|).

namespace OMA.R_hypercube_queue_number_logarithmic_deficit_R1

open OMA.S_hypercube_queue_number_logarithmic_deficit

section HypercubeCombinatorics

private abbrev QVert (n : ℕ) := Fin n → Fin 2

private def flipBit {n : ℕ} (x : QVert n) (i : Fin n) : QVert n :=
  Function.update x i (if x i = 0 then 1 else 0)

private lemma flipBit_apply_self {n : ℕ} (x : QVert n) (i : Fin n) :
    flipBit x i i = if x i = 0 then 1 else 0 := by
  simp [flipBit]

private lemma flipBit_apply_ne {n : ℕ} (x : QVert n) {i j : Fin n} (h : j ≠ i) :
    flipBit x i j = x j := by
  simp [flipBit, h]

private lemma fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

private lemma flipBit_ne_self {n : ℕ} (x : QVert n) (i : Fin n) :
    flipBit x i i ≠ x i := by
  rw [flipBit_apply_self]
  rcases fin2_cases (x i) with hx | hx <;> simp [hx]

private lemma flipBit_involutive {n : ℕ} (i : Fin n) :
    Function.Involutive (fun x : QVert n => flipBit x i) := by
  intro x
  funext j
  by_cases h : j = i
  · subst h
    simp only [flipBit_apply_self]
    rcases fin2_cases (x j) with hx | hx <;> simp [hx]
  · simp [flipBit_apply_ne, h]

private lemma flipBit_injective {n : ℕ} (x : QVert n) :
    Function.Injective (flipBit x) := by
  intro i j hij
  by_contra hne
  have h1 := congrFun hij i
  rw [flipBit_apply_self, flipBit_apply_ne x hne] at h1
  rcases fin2_cases (x i) with hx | hx <;> simp [hx] at h1

private lemma hypercube_adj_flipBit {n : ℕ} (x : QVert n) (i : Fin n) :
    (hypercube n).Adj x (flipBit x i) := by
  change hammingDist x (flipBit x i) = 1
  rw [hammingDist]
  have hfilt : (Finset.univ.filter fun j : Fin n => x j ≠ flipBit x i j) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hne
      by_contra hji
      exact hne (flipBit_apply_ne x hji).symm
    · intro hji
      rw [hji]
      exact (flipBit_ne_self x i).symm
  rw [hfilt, Finset.card_singleton]

private lemma hypercube_adj_iff_exists_flipBit {n : ℕ} (x y : QVert n) :
    (hypercube n).Adj x y ↔ ∃ i : Fin n, y = flipBit x i := by
  constructor
  · intro hadj
    change hammingDist x y = 1 at hadj
    rw [hammingDist, Finset.card_eq_one] at hadj
    obtain ⟨i, hi⟩ := hadj
    refine ⟨i, ?_⟩
    funext j
    by_cases hji : j = i
    · subst hji
      have hmem : j ∈ Finset.univ.filter (fun k : Fin n => x k ≠ y k) := by
        rw [hi]; exact Finset.mem_singleton_self j
      have hne : x j ≠ y j := (Finset.mem_filter.mp hmem).2
      rw [flipBit_apply_self]
      rcases fin2_cases (x j) with hx | hx <;> rcases fin2_cases (y j) with hy | hy <;> simp_all
    · have hnot : j ∉ Finset.univ.filter (fun k : Fin n => x k ≠ y k) := by
        rw [hi, Finset.mem_singleton]; exact hji
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
      rw [flipBit_apply_ne x hji, hnot]
  · rintro ⟨i, rfl⟩
    exact hypercube_adj_flipBit x i

private def xorVert {n : ℕ} (x y : QVert n) : QVert n :=
  fun i => if x i = y i then 0 else 1

private lemma xorVert_self {n : ℕ} (x : QVert n) : xorVert x x = 0 := by
  funext i
  simp [xorVert]

private lemma xorVert_involutive {n : ℕ} (v : QVert n) :
    Function.Involutive (xorVert v) := by
  intro x
  funext i
  dsimp [xorVert]
  rcases fin2_cases (v i) with hv | hv <;> rcases fin2_cases (x i) with hx | hx <;> simp [hv, hx]

private lemma xorVert_adj_iff {n : ℕ} (v x y : QVert n) :
    (hypercube n).Adj (xorVert v x) (xorVert v y) ↔ (hypercube n).Adj x y := by
  change hammingDist (xorVert v x) (xorVert v y) = 1 ↔ hammingDist x y = 1
  have hdist : hammingDist (xorVert v x) (xorVert v y) = hammingDist x y := by
    simp only [hammingDist]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [xorVert]
    rcases fin2_cases (v i) with hv | hv <;> rcases fin2_cases (x i) with hx | hx <;>
      rcases fin2_cases (y i) with hy | hy <;> simp [hv, hx, hy]
  rw [hdist]

private lemma xorVert_flipBit {n : ℕ} (v x : QVert n) (i : Fin n) :
    xorVert v (flipBit x i) = flipBit (xorVert v x) i := by
  funext j
  by_cases h : j = i
  · subst h
    simp only [xorVert, flipBit_apply_self]
    rcases fin2_cases (v j) with hv | hv <;> rcases fin2_cases (x j) with hx | hx <;> simp [hv, hx]
  · simp [xorVert, flipBit_apply_ne, h]

private lemma card_QVert (n : ℕ) : Fintype.card (QVert n) = 2 ^ n := by
  simp [QVert]

private lemma hypercube_edgeSet_card (n : ℕ) [DecidableRel (hypercube n).Adj] :
    2 * (hypercube n).edgeFinset.card = n * 2 ^ n := by
  have hhs := (hypercube n).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : QVert n, (hypercube n).degree v = n := by
    intro v
    have heq : (hypercube n).neighborFinset v = Finset.univ.image (flipBit v) := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and,
        hypercube_adj_iff_exists_flipBit, eq_comm]
    rw [SimpleGraph.degree, heq,
        Finset.card_image_of_injective _ (flipBit_injective v), Finset.card_univ, Fintype.card_fin]
  simp only [hdeg, Finset.sum_const, Finset.card_univ, card_QVert, smul_eq_mul] at hhs
  linarith

end HypercubeCombinatorics

section MirskyAndQueueNumber

private def HasNestedChain {V : Type*} (G : SimpleGraph V) (f : V → ℕ) (m : ℕ) : Prop :=
  ∃ a b : Fin m → V,
    (∀ i : Fin m, G.Adj (a i) (b i)) ∧
    StrictMono (fun i => f (a i)) ∧
    StrictAnti (fun i => f (b i)) ∧
    (∀ i : Fin m, f (a i) < f (b i))

private lemma hasNestedChain_mono {V : Type*} {G : SimpleGraph V} {f : V → ℕ} {m₁ m₂ : ℕ}
    (hle : m₁ ≤ m₂) (h : HasNestedChain G f m₂) : HasNestedChain G f m₁ := by
  rcases h with ⟨a, b, hadj, ha, hb, hab⟩
  refine ⟨fun i => a (Fin.castLE hle i), fun i => b (Fin.castLE hle i),
    fun i => hadj _, fun i j hij => ha hij, fun i j hij => hb hij, fun i => hab _⟩

private lemma hasNestedChain_zero {V : Type*} (G : SimpleGraph V) (f : V → ℕ) :
    HasNestedChain G f 0 :=
  ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

private lemma hasQueueLayout_mono {V : Type*} {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (h : HasQueueLayout G k₁) : HasQueueLayout G k₂ := by
  rcases h with ⟨f, hfinj, col, hcol⟩
  refine ⟨f, hfinj, fun e => Fin.castLE hle (col e), fun a b c d had hbc h1 h2 h3 heq => ?_⟩
  exact hcol a b c d had hbc h1 h2 h3 (Fin.castLE_injective hle heq)

private lemma hasQueueLayout_exists_finite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ k : ℕ, HasQueueLayout G k := by
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let eE : G.edgeSet ≃ Fin (Fintype.card G.edgeSet) := Fintype.equivFin G.edgeSet
  refine ⟨Fintype.card G.edgeSet, fun v => (eV v).val,
    fun u v h => eV.injective (Fin.ext h), fun e => eE e, ?_⟩
  intro a b c d had hbc h1 h2 h3 heq
  have hEq := eE.injective heq
  have hsym : s(a, d) = s(b, c) := congrArg Subtype.val hEq
  rw [Sym2.eq_iff] at hsym
  rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private lemma queueNumber_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasQueueLayout G (queueNumber G) ∧ ∀ k : ℕ, HasQueueLayout G k → queueNumber G ≤ k := by
  have hne : {k : ℕ | HasQueueLayout G k}.Nonempty := hasQueueLayout_exists_finite G
  exact ⟨Nat.sInf_mem hne, fun k hk => Nat.sInf_le hk⟩

private lemma nestedChain_le_queues {V : Type*} {G : SimpleGraph V} {f : V → ℕ} {k m : ℕ}
    (col : G.edgeSet → Fin k)
    (hcol : ∀ a b c d : V, ∀ (had : G.Adj a d) (hbc : G.Adj b c),
      f a < f b → f b < f c → f c < f d →
        col ⟨s(a, d), had⟩ ≠ col ⟨s(b, c), hbc⟩)
    (hchain : HasNestedChain G f m) :
    m ≤ k := by
  rcases hchain with ⟨a, b, hadj, ha, hb, hab⟩
  have hinj : Function.Injective (fun i : Fin m => col ⟨s(a i, b i), hadj i⟩) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcol (a i) (a j) (b j) (b i) (hadj i) (hadj j) (ha hlt) (hab j) (hb hlt) hij
    · exact hcol (a j) (a i) (b i) (b j) (hadj j) (hadj i) (ha hgt) (hab i) (hb hgt) hij.symm
  simpa using Fintype.card_le_of_injective _ hinj

private noncomputable def edgeLeft {V : Type*} (f : V → ℕ) (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun u v => min (f u) (f v), fun _ _ => min_comm _ _⟩ e

private noncomputable def edgeRight {V : Type*} (f : V → ℕ) (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun u v => max (f u) (f v), fun _ _ => max_comm _ _⟩ e

private lemma edgeLeft_lt_edgeRight {V : Type*} {G : SimpleGraph V} {f : V → ℕ}
    (hfinj : Function.Injective f) (e : G.edgeSet) :
    edgeLeft f e.1 < edgeRight f e.1 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hne : u ≠ v := G.ne_of_adj he
    have hfne : f u ≠ f v := fun h => hne (hfinj h)
    simp only [edgeLeft, edgeRight, Sym2.lift_mk]
    omega

private lemma exists_endpoints_of_edge {V : Type*} {G : SimpleGraph V} {f : V → ℕ}
    (_hfinj : Function.Injective f) (e : G.edgeSet) :
    ∃ u v : V, G.Adj u v ∧ s(u, v) = e.1 ∧ f u = edgeLeft f e.1 ∧ f v = edgeRight f e.1 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    simp only [edgeLeft, edgeRight, Sym2.lift_mk]
    by_cases hxy : f x ≤ f y
    · exact ⟨x, y, he, rfl, (min_eq_left hxy).symm, (max_eq_right hxy).symm⟩
    · refine ⟨y, x, he.symm, Sym2.eq_swap, ?_, ?_⟩
      · exact (min_eq_right (le_of_not_ge hxy)).symm
      · exact (max_eq_left (le_of_not_ge hxy)).symm

private lemma mirsky_coloring_of_no_nestedChain {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ) (hfinj : Function.Injective f)
    (k : ℕ) (hno : ¬ HasNestedChain G f (k + 1)) :
    ∃ col : G.edgeSet → Fin k,
      ∀ a b c d : V, ∀ (had : G.Adj a d) (hbc : G.Adj b c),
        f a < f b → f b < f c → f c < f d →
          col ⟨s(a, d), had⟩ ≠ col ⟨s(b, c), hbc⟩ := by
  classical
  let IsChainEnding (e : G.edgeSet) (m : ℕ) : Prop :=
    ∃ c : Fin (m + 1) → G.edgeSet,
      c (Fin.last m) = e ∧
      StrictMono (fun i => edgeLeft f (c i).1) ∧
      StrictAnti (fun i => edgeRight f (c i).1)
  have hchain_lt : ∀ (e : G.edgeSet) (m : ℕ), IsChainEnding e m → m < k := by
    intro e m ⟨c, _, hl, hr⟩
    by_contra hge
    have hle : k + 1 ≤ m + 1 := by omega
    apply hno
    have hex : ∀ i : Fin (k + 1),
        ∃ uv : V × V, G.Adj uv.1 uv.2 ∧ f uv.1 = edgeLeft f (c (Fin.castLE hle i)).1 ∧
          f uv.2 = edgeRight f (c (Fin.castLE hle i)).1 := by
      intro i
      obtain ⟨u, v, hadj, _, hu, hv⟩ := exists_endpoints_of_edge hfinj (c (Fin.castLE hle i))
      exact ⟨(u, v), hadj, hu, hv⟩
    choose uv huv using hex
    refine ⟨fun i => (uv i).1, fun i => (uv i).2, fun i => (huv i).1, ?_, ?_, ?_⟩
    · intro i j hij
      dsimp only
      rw [(huv i).2.1, (huv j).2.1]
      exact hl hij
    · intro i j hij
      dsimp only
      rw [(huv i).2.2, (huv j).2.2]
      exact hr hij
    · intro i
      rw [(huv i).2.1, (huv i).2.2]
      exact edgeLeft_lt_edgeRight hfinj _
  have hchain_zero : ∀ e : G.edgeSet, IsChainEnding e 0 := by
    intro e
    refine ⟨fun _ => e, rfl, ?_, ?_⟩
    · intro i j hij
      fin_cases i; fin_cases j; omega
    · intro i j hij
      fin_cases i; fin_cases j; omega
  have hheight_ex : ∀ e : G.edgeSet,
      ∃ h : ℕ, h < k ∧ IsChainEnding e h ∧ ∀ m, IsChainEnding e m → m ≤ h := by
    intro e
    let S : Finset ℕ := (Finset.range k).filter (fun m => IsChainEnding e m)
    have h0 : 0 ∈ S := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hchain_lt e 0 (hchain_zero e), hchain_zero e⟩
    have hSne : S.Nonempty := ⟨0, h0⟩
    refine ⟨S.max' hSne, ?_, ?_, ?_⟩
    · exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S hSne)).1
    · exact (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    · intro m hm
      exact Finset.le_max' S m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hchain_lt e m hm), hm⟩)
  choose height hheight using hheight_ex
  refine ⟨fun e => ⟨height e, (hheight e).1⟩, ?_⟩
  intro a b c d had hbc h1 h2 h3 heq
  have hval : height ⟨s(a, d), had⟩ = height ⟨s(b, c), hbc⟩ := congrArg Fin.val heq
  rcases (hheight ⟨s(a, d), had⟩).2.1 with ⟨ch, hch_last, hch_l, hch_r⟩
  let e1 : G.edgeSet := ⟨s(a, d), had⟩
  let e2 : G.edgeSet := ⟨s(b, c), hbc⟩
  have he1_l : edgeLeft f e1.1 = f a := by
    simp only [e1, edgeLeft, Sym2.lift_mk]
    exact min_eq_left (by omega)
  have he1_r : edgeRight f e1.1 = f d := by
    simp only [e1, edgeRight, Sym2.lift_mk]
    exact max_eq_right (by omega)
  have he2_l : edgeLeft f e2.1 = f b := by
    simp only [e2, edgeLeft, Sym2.lift_mk]
    exact min_eq_left (by omega)
  have he2_r : edgeRight f e2.1 = f c := by
    simp only [e2, edgeRight, Sym2.lift_mk]
    exact max_eq_right (by omega)
  have hstep : IsChainEnding e2 (height e1 + 1) := by
    refine ⟨Fin.snoc ch e2, Fin.snoc_last _ _, ?_, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · intro hij
        exact (not_lt_of_ge (Fin.le_last j) hij).elim
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro _
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          have hle : edgeLeft f (ch i').1 ≤ edgeLeft f (ch (Fin.last (height e1))).1 :=
            hch_l.monotone (Fin.le_last i')
          have hch_e1 : ch (Fin.last (height e1)) = e1 := hch_last
          rw [hch_e1, he1_l] at hle
          rw [he2_l]
          omega
        · intro hij
          simp only [Fin.snoc_castSucc]
          exact hch_l (Fin.castSucc_lt_castSucc_iff.mp hij)
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · intro hij
        exact (not_lt_of_ge (Fin.le_last j) hij).elim
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro _
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          have hge : edgeRight f (ch (Fin.last (height e1))).1 ≤ edgeRight f (ch i').1 :=
            hch_r.antitone (Fin.le_last i')
          have hch_e1 : ch (Fin.last (height e1)) = e1 := hch_last
          rw [hch_e1, he1_r] at hge
          rw [he2_r]
          omega
        · intro hij
          simp only [Fin.snoc_castSucc]
          exact hch_r (Fin.castSucc_lt_castSucc_iff.mp hij)
  have hle := (hheight e2).2.2 (height e1 + 1) hstep
  change height e1 = height e2 at hval
  omega

private lemma le_queueNumber_iff_forall_hasNestedChain {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    m ≤ queueNumber G ↔ ∀ f : V → ℕ, Function.Injective f → HasNestedChain G f m := by
  constructor
  · intro hm f hfinj
    by_contra hno
    rcases m with _ | m'
    · exact hno (hasNestedChain_zero G f)
    · obtain ⟨col, hcol⟩ := mirsky_coloring_of_no_nestedChain G f hfinj m' hno
      have hle : queueNumber G ≤ m' := (queueNumber_spec G).2 m' ⟨f, hfinj, col, hcol⟩
      omega
  · intro hforall
    obtain ⟨f, hfinj, col, hcol⟩ := (queueNumber_spec G).1
    exact nestedChain_le_queues col hcol (hforall f hfinj)

private lemma hasNestedChain_of_orderEquiv {V : Type*} {G : SimpleGraph V} {f g : V → ℕ} {m : ℕ}
    (hord : ∀ u v : V, f u < f v ↔ g u < g v) (h : HasNestedChain G f m) :
    HasNestedChain G g m := by
  rcases h with ⟨a, b, hadj, ha, hb, hab⟩
  exact ⟨a, b, hadj, fun i j hij => (hord _ _).mp (ha hij),
    fun i j hij => (hord _ _).mp (hb hij), fun i => (hord _ _).mp (hab i)⟩

private lemma exists_order_equiv_bijection {V : Type*} [Fintype V]
    (f : V → ℕ) (hfinj : Function.Injective f) :
    ∃ π : V ≃ Fin (Fintype.card V), ∀ u v : V, f u < f v ↔ (π u).val < (π v).val := by
  classical
  let S : Finset ℕ := Finset.univ.image f
  have hScard : S.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ]
  let emb : Fin (Fintype.card V) ↪o ℕ := S.orderEmbOfFin hScard
  have hmem : ∀ v : V, ∃ i : Fin (Fintype.card V), emb i = f v := by
    intro v
    have hv : f v ∈ (S : Set ℕ) := Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ v))
    rw [← Finset.range_orderEmbOfFin S hScard] at hv
    exact Set.mem_range.mp hv
  choose toF htoF using hmem
  have htoF_inj : Function.Injective toF := by
    intro u v huv
    apply hfinj
    rw [← htoF u, ← htoF v, huv]
  let π : V ≃ Fin (Fintype.card V) := Equiv.ofBijective toF
    ((Fintype.bijective_iff_injective_and_card toF).mpr ⟨htoF_inj, by simp⟩)
  refine ⟨π, fun u v => ?_⟩
  have h1 : emb (π u) = f u := htoF u
  have h2 : emb (π v) = f v := htoF v
  rw [← h1, ← h2]
  exact emb.lt_iff_lt.trans Fin.lt_def

private lemma hypercube_le_queueNumber_iff_normalized (n m : ℕ) :
    m ≤ queueNumber (hypercube n) ↔
      ∀ π : QVert n ≃ Fin (2 ^ n), (π 0).val = 0 →
        HasNestedChain (hypercube n) (fun v => (π v).val) m := by
  classical
  rw [le_queueNumber_iff_forall_hasNestedChain]
  constructor
  · intro h π _
    exact h (fun v => (π v).val) (fun u v huv => π.injective (Fin.ext huv))
  · intro h f hfinj
    obtain ⟨π₀, hπ₀⟩ := exists_order_equiv_bijection f hfinj
    let eCard : Fin (Fintype.card (QVert n)) ≃ Fin (2 ^ n) := finCongr (card_QVert n)
    let π₁ : QVert n ≃ Fin (2 ^ n) := π₀.trans eCard
    have hπ₁ : ∀ u v : QVert n, f u < f v ↔ (π₁ u).val < (π₁ v).val := by
      intro u v
      simpa [π₁, eCard] using hπ₀ u v
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    let v₀ : QVert n := π₁.symm ⟨0, hpos⟩
    let xorEquiv : QVert n ≃ QVert n :=
      { toFun := xorVert v₀
        invFun := xorVert v₀
        left_inv := xorVert_involutive v₀
        right_inv := xorVert_involutive v₀ }
    let π : QVert n ≃ Fin (2 ^ n) := xorEquiv.trans π₁
    have hπ0 : (π 0).val = 0 := by
      have h0 : xorVert v₀ 0 = v₀ := by
        funext i
        dsimp [xorVert]
        rcases fin2_cases (v₀ i) with hvi | hvi <;> simp [hvi]
      change (π₁ (xorVert v₀ 0)).val = 0
      rw [h0]
      simp [v₀]
    rcases h π hπ0 with ⟨a, b, hadj, ha, hb, hab⟩
    refine ⟨fun i => xorVert v₀ (a i), fun i => xorVert v₀ (b i), ?_, ?_, ?_, ?_⟩
    · intro i
      exact (xorVert_adj_iff v₀ (a i) (b i)).mpr (hadj i)
    · intro i j hij
      exact (hπ₁ _ _).mpr (ha hij)
    · intro i j hij
      exact (hπ₁ _ _).mpr (hb hij)
    · intro i
      exact (hπ₁ _ _).mpr (hab i)

private lemma queueNumber_hypercube_mono {m n : ℕ} (hle : m ≤ n) :
    queueNumber (hypercube m) ≤ queueNumber (hypercube n) := by
  classical
  let emb : QVert m → QVert n := fun x j =>
    if h : j.val < m then x ⟨j.val, h⟩ else 0
  have hemb_inj : Function.Injective emb := by
    intro x y hxy
    funext i
    have hi := congrFun hxy ⟨i.val, lt_of_lt_of_le i.isLt hle⟩
    simp [emb, i.isLt] at hi
    exact hi
  have hemb_adj : ∀ x y : QVert m, (hypercube m).Adj x y → (hypercube n).Adj (emb x) (emb y) := by
    intro x y hxy
    rw [hypercube_adj_iff_exists_flipBit] at hxy ⊢
    rcases hxy with ⟨i, rfl⟩
    refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hle⟩, ?_⟩
    funext j
    by_cases hj : j.val < m
    · by_cases hji : j.val = i.val
      · have hjeq : j = ⟨i.val, lt_of_lt_of_le i.isLt hle⟩ := Fin.ext hji
        subst hjeq
        simp [emb, i.isLt, flipBit_apply_self]
      · have hne1 : (⟨j.val, hj⟩ : Fin m) ≠ i := fun h => hji (congrArg Fin.val h)
        have hne2 : j ≠ ⟨i.val, lt_of_lt_of_le i.isLt hle⟩ := fun h => hji (congrArg Fin.val h)
        simp [emb, hj, flipBit_apply_ne _ hne1, flipBit_apply_ne _ hne2]
    · have hne2 : j ≠ ⟨i.val, lt_of_lt_of_le i.isLt hle⟩ := by
        intro h
        have := congrArg Fin.val h
        exact hj (this ▸ i.isLt)
      simp [emb, hj, flipBit_apply_ne _ hne2]
  obtain ⟨f, hfinj, col, hcol⟩ := (queueNumber_spec (hypercube n)).1
  refine (queueNumber_spec (hypercube m)).2 (queueNumber (hypercube n)) ?_
  refine ⟨f ∘ emb, hfinj.comp hemb_inj,
    fun e => col ⟨Sym2.map emb e.1, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v => exact hemb_adj u v he⟩, ?_⟩
  intro a b c d had hbc h1 h2 h3
  exact hcol (emb a) (emb b) (emb c) (emb d) (hemb_adj a d had) (hemb_adj b c hbc) h1 h2 h3

end MirskyAndQueueNumber

section SmallValuesAndEdgeBound

private lemma queueNumber_hypercube_zero : queueNumber (hypercube 0) = 0 := by
  classical
  apply le_antisymm _ (Nat.zero_le _)
  refine (queueNumber_spec (hypercube 0)).2 0 ?_
  have hEmpty : IsEmpty (hypercube 0).edgeSet :=
    ⟨fun ⟨e, he⟩ => by
      induction e using Sym2.ind with
      | _ u v =>
        exact (hypercube 0).ne_of_adj he (by funext i; exact i.elim0)⟩
  refine ⟨fun _ => 0, fun x y _ => by funext i; exact i.elim0, fun e => (hEmpty.false e).elim, ?_⟩
  intro a b c d had _ _ _ _
  exact False.elim ((hypercube 0).ne_of_adj had (by funext i; exact i.elim0))

private lemma queueNumber_hypercube_one : queueNumber (hypercube 1) = 1 := by
  classical
  apply le_antisymm
  · refine (queueNumber_spec (hypercube 1)).2 1 ?_
    refine ⟨fun v => (v 0).val, fun x y h => by
      funext i; fin_cases i; exact Fin.ext h, fun _ => 0, ?_⟩
    intro a b c d _ _ h1 h2 h3
    dsimp only at h1 h2 h3
    have ha := (a 0).isLt
    have hd := (d 0).isLt
    omega
  · rw [le_queueNumber_iff_forall_hasNestedChain]
    intro f hfinj
    let v0 : QVert 1 := fun _ => 0
    let v1 : QVert 1 := fun _ => 1
    have hadj : (hypercube 1).Adj v0 v1 := by
      rw [hypercube_adj_iff_exists_flipBit]
      refine ⟨0, ?_⟩
      funext i
      fin_cases i
      simp [v0, v1, flipBit]
    have hne : f v0 ≠ f v1 := fun h => by
      have := congrFun (hfinj h) 0
      simp [v0, v1] at this
    by_cases hlt : f v0 < f v1
    · refine ⟨fun _ => v0, fun _ => v1, fun _ => hadj, ?_, ?_, fun _ => hlt⟩
      · intro i j hij; fin_cases i; fin_cases j; exact (lt_irrefl _ hij).elim
      · intro i j hij; fin_cases i; fin_cases j; exact (lt_irrefl _ hij).elim
    · refine ⟨fun _ => v1, fun _ => v0, fun _ => hadj.symm, ?_, ?_, fun _ => by dsimp only; omega⟩
      · intro i j hij; fin_cases i; fin_cases j; exact (lt_irrefl _ hij).elim
      · intro i j hij; fin_cases i; fin_cases j; exact (lt_irrefl _ hij).elim

private lemma queueNumber_hypercube_two : queueNumber (hypercube 2) = 1 := by
  classical
  apply le_antisymm
  · refine (queueNumber_spec (hypercube 2)).2 1 ?_
    refine ⟨fun v => 2 * (v 0).val + (v 1).val, ?_, fun _ => 0, ?_⟩
    · intro x y h
      dsimp only at h
      have hx0 := (x 0).isLt
      have hx1 := (x 1).isLt
      have hy0 := (y 0).isLt
      have hy1 := (y 1).isLt
      funext i
      fin_cases i
      · apply Fin.ext; change (x 0).val = (y 0).val; omega
      · apply Fin.ext; change (x 1).val = (y 1).val; omega
    · intro a b c d had hbc h1 h2 h3
      dsimp only at h1 h2 h3
      have ha0 := (a 0).isLt; have ha1 := (a 1).isLt
      have hb0 := (b 0).isLt; have hb1 := (b 1).isLt
      have hc0 := (c 0).isLt; have hc1 := (c 1).isLt
      have hd0 := (d 0).isLt; have hd1 := (d 1).isLt
      have ha_eq : a 0 = 0 ∧ a 1 = 0 := ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      have hd_eq : d 0 = 1 ∧ d 1 = 1 := ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      rw [hypercube_adj_iff_exists_flipBit] at had
      rcases had with ⟨i, hi⟩
      fin_cases i
      · have := congrFun hi 1
        simp [flipBit, ha_eq.1, ha_eq.2, hd_eq.2] at this
      · have := congrFun hi 0
        simp [flipBit, ha_eq.1, ha_eq.2, hd_eq.1] at this
  · calc
      1 = queueNumber (hypercube 1) := queueNumber_hypercube_one.symm
      _ ≤ queueNumber (hypercube 2) := queueNumber_hypercube_mono (by omega)

private lemma single_queue_edge_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V ≃ Fin (Fintype.card V)) (hN : 2 ≤ Fintype.card V)
    (F : Finset G.edgeSet)
    (hno : ∀ e₁ ∈ F, ∀ e₂ ∈ F,
      ¬ (edgeLeft (fun v => (π v).val) e₁.1 < edgeLeft (fun v => (π v).val) e₂.1 ∧
         edgeRight (fun v => (π v).val) e₂.1 < edgeRight (fun v => (π v).val) e₁.1)) :
    F.card ≤ 2 * Fintype.card V - 3 := by
  let f : V → ℕ := fun v => (π v).val
  have hfinj : Function.Injective f := fun u v h => π.injective (Fin.ext h)
  let sumMap : G.edgeSet → ℕ := fun e => edgeLeft f e.1 + edgeRight f e.1
  have hinj : Set.InjOn sumMap (F : Set G.edgeSet) := by
    intro e₁ he₁ e₂ he₂ heq
    have hl1 := edgeLeft_lt_edgeRight hfinj e₁
    have hl2 := edgeLeft_lt_edgeRight hfinj e₂
    rcases lt_trichotomy (edgeLeft f e₁.1) (edgeLeft f e₂.1) with hlt | hle_eq | hgt
    · exfalso
      have hr : edgeRight f e₂.1 < edgeRight f e₁.1 := by dsimp [sumMap] at heq; omega
      exact hno e₁ he₁ e₂ he₂ ⟨hlt, hr⟩
    · have hr_eq : edgeRight f e₁.1 = edgeRight f e₂.1 := by dsimp [sumMap] at heq; omega
      obtain ⟨u₁, v₁, _, hs₁, hu₁, hv₁⟩ := exists_endpoints_of_edge hfinj e₁
      obtain ⟨u₂, v₂, _, hs₂, hu₂, hv₂⟩ := exists_endpoints_of_edge hfinj e₂
      have hu : u₁ = u₂ := hfinj (by rw [hu₁, hu₂, hle_eq])
      have hv : v₁ = v₂ := hfinj (by rw [hv₁, hv₂, hr_eq])
      apply Subtype.ext
      rw [← hs₁, ← hs₂, hu, hv]
    · exfalso
      have hr : edgeRight f e₁.1 < edgeRight f e₂.1 := by dsimp [sumMap] at heq; omega
      exact hno e₂ he₂ e₁ he₁ ⟨hgt, hr⟩
  have himg : F.image sumMap ⊆ Finset.Icc 1 (2 * Fintype.card V - 3) := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨e, _, rfl⟩
    obtain ⟨u, v, _, _, hu, hv⟩ := exists_endpoints_of_edge hfinj e
    have hlt := edgeLeft_lt_edgeRight hfinj e
    have hu_lt : (π u).val < Fintype.card V := (π u).isLt
    have hv_lt : (π v).val < Fintype.card V := (π v).isLt
    rw [Finset.mem_Icc]
    dsimp [sumMap, f] at *
    omega
  calc
    F.card = (F.image sumMap).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 (2 * Fintype.card V - 3)).card := Finset.card_le_card himg
    _ = 2 * Fintype.card V - 3 := by rw [Nat.card_Icc]; omega

private lemma universal_edge_queue_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hN : 2 ≤ Fintype.card V) :
    G.edgeFinset.card ≤ queueNumber G * (2 * Fintype.card V - 3) := by
  classical
  obtain ⟨f, hfinj, col, hcol⟩ := (queueNumber_spec G).1
  obtain ⟨π, hπ⟩ := exists_order_equiv_bijection f hfinj
  have hcol_π : ∀ a b c d : V, ∀ (had : G.Adj a d) (hbc : G.Adj b c),
      (π a).val < (π b).val → (π b).val < (π c).val → (π c).val < (π d).val →
        col ⟨s(a, d), had⟩ ≠ col ⟨s(b, c), hbc⟩ := by
    intro a b c d had hbc h1 h2 h3
    exact hcol a b c d had hbc ((hπ a b).mpr h1) ((hπ b c).mpr h2) ((hπ c d).mpr h3)
  have hcardE : G.edgeFinset.card = (Finset.univ : Finset G.edgeSet).card := by
    rw [Finset.card_univ, SimpleGraph.edgeFinset, Set.toFinset_card]
  rw [hcardE]
  have hpart : (Finset.univ : Finset G.edgeSet).card =
      ∑ c : Fin (queueNumber G), (Finset.univ.filter fun e : G.edgeSet => col e = c).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext e
      simp
    · intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      rw [Finset.mem_filter] at he₁ he₂
      exact hne (he₁.2.symm.trans he₂.2)
  rw [hpart]
  calc
    (∑ c : Fin (queueNumber G), (Finset.univ.filter fun e : G.edgeSet => col e = c).card)
      ≤ ∑ _c : Fin (queueNumber G), (2 * Fintype.card V - 3) := by
        refine Finset.sum_le_sum fun c _ => single_queue_edge_bound G π hN _ ?_
        intro e₁ he₁ e₂ he₂ ⟨hl, hr⟩
        have hc₁ : col e₁ = c := (Finset.mem_filter.mp he₁).2
        have hc₂ : col e₂ = c := (Finset.mem_filter.mp he₂).2
        have hπinj : Function.Injective (fun v => (π v).val) :=
          fun u v h => π.injective (Fin.ext h)
        obtain ⟨a, d, had, hs₁, ha, hd⟩ := exists_endpoints_of_edge hπinj e₁
        obtain ⟨b, c', hbc, hs₂, hb, hc'⟩ := exists_endpoints_of_edge hπinj e₂
        have hlt2 := edgeLeft_lt_edgeRight hπinj e₂
        rw [← ha, ← hb] at hl
        rw [← hc', ← hd] at hr
        rw [← hb, ← hc'] at hlt2
        have hneq := hcol_π a b c' d had hbc hl hlt2 hr
        have he1_eq : (⟨s(a, d), had⟩ : G.edgeSet) = e₁ := Subtype.ext hs₁
        have he2_eq : (⟨s(b, c'), hbc⟩ : G.edgeSet) = e₂ := Subtype.ext hs₂
        rw [he1_eq, he2_eq, hc₁, hc₂] at hneq
        exact hneq rfl
    _ = queueNumber G * (2 * Fintype.card V - 3) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma hypercube_quarter_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    n + 1 ≤ 4 * queueNumber (hypercube n) := by
  classical
  have hN : 2 ≤ Fintype.card (QVert n) := by
    rw [card_QVert]
    exact Nat.le_self_pow (by omega) 2
  have hb := universal_edge_queue_bound (hypercube n) hN
  rw [card_QVert] at hb
  have he := hypercube_edgeSet_card n
  have hpow : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega) 2
  have h1 : n * 2 ^ n ≤ queueNumber (hypercube n) * (4 * 2 ^ n - 6) := by
    have hsub : 2 * (2 * 2 ^ n - 3) = 4 * 2 ^ n - 6 := by omega
    calc
      n * 2 ^ n = 2 * (hypercube n).edgeFinset.card := he.symm
      _ ≤ 2 * (queueNumber (hypercube n) * (2 * 2 ^ n - 3)) := Nat.mul_le_mul_left 2 hb
      _ = queueNumber (hypercube n) * (2 * (2 * 2 ^ n - 3)) := by ring
      _ = queueNumber (hypercube n) * (4 * 2 ^ n - 6) := by rw [hsub]
  have hqpos : 1 ≤ queueNumber (hypercube n) := by
    calc
      1 = queueNumber (hypercube 1) := queueNumber_hypercube_one.symm
      _ ≤ queueNumber (hypercube n) := queueNumber_hypercube_mono hn
  have hstrict : queueNumber (hypercube n) * (4 * 2 ^ n - 6) <
      queueNumber (hypercube n) * (4 * 2 ^ n) := by
    refine Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hlt : n * 2 ^ n < (4 * queueNumber (hypercube n)) * 2 ^ n := by
    calc
      n * 2 ^ n ≤ queueNumber (hypercube n) * (4 * 2 ^ n - 6) := h1
      _ < queueNumber (hypercube n) * (4 * 2 ^ n) := hstrict
      _ = (4 * queueNumber (hypercube n)) * 2 ^ n := by ring
  have hlt' : n < 4 * queueNumber (hypercube n) :=
    Nat.lt_of_mul_lt_mul_right hlt
  omega

end SmallValuesAndEdgeBound

section StructuredOrderingClasses

private def IsLinearWeightOrder {n : ℕ} (π : QVert n ≃ Fin (2 ^ n)) : Prop :=
  ∃ w : Fin n → ℝ,
    ∀ x y : QVert n,
      (∑ i : Fin n, w i * ((x i).val : ℝ)) < (∑ i : Fin n, w i * ((y i).val : ℝ)) ↔
        (π x).val < (π y).val

private def IsCosetBlockOrder {n : ℕ} (π : QVert n ≃ Fin (2 ^ n)) : Prop :=
  ∃ (d : ℕ) (_ : d ≤ n) (_ : n ≤ 2 ^ d)
    (L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n - d) → ZMod 2)),
    Function.Surjective L ∧ (d : ℝ) ≤ Real.logb 2 n + 1 ∧
    ∀ x y x' y' : QVert n,
      L (fun i => ((x i).val : ZMod 2)) = L (fun i => ((x' i).val : ZMod 2)) →
      L (fun i => ((y i).val : ZMod 2)) = L (fun i => ((y' i).val : ZMod 2)) →
      L (fun i => ((x i).val : ZMod 2)) ≠ L (fun i => ((y i).val : ZMod 2)) →
      (π x).val < (π y).val → (π x').val < (π y').val

private lemma greedy_pair_deletion {n : ℕ} (w : Fin n → ℝ) (hw_inj : Function.Injective w) :
    ∀ (m : ℕ) (S : Finset (Fin n)), 2 * m ≤ S.card →
      ∃ (p q : Fin m → Fin n) (R : Finset (Fin n)),
        R ⊆ S ∧ R.card = S.card - 2 * m ∧
        (∀ r : Fin m, p r ∈ S ∧ q r ∈ S ∧ p r ∉ R ∧ q r ∉ R ∧ w (p r) < w (q r)) ∧
        (∀ r₁ r₂ : Fin m, r₁ ≠ r₂ → p r₁ ≠ p r₂ ∧ q r₁ ≠ q r₂ ∧ p r₁ ≠ q r₂) ∧
        (∀ r : Fin m, p r ≠ q r) ∧
        (∀ r : Fin m, ∀ i ∈ R, ∀ j ∈ R, w i < w j → w (q r) - w (p r) ≤ w j - w i) := by
  intro m
  induction m with
  | zero =>
    intro S _
    exact ⟨Fin.elim0, Fin.elim0, S, Finset.Subset.rfl, by simp,
      fun r => r.elim0, fun r => r.elim0, fun r => r.elim0, fun r => r.elim0⟩
  | succ m ih =>
    intro S hScard
    classical
    let P : Finset (Fin n × Fin n) := (S ×ˢ S).filter fun xy => w xy.1 < w xy.2
    have hPne : P.Nonempty := by
      have h2 : 1 < S.card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
      have hne : w x ≠ w y := fun h => hxy (hw_inj h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hlt⟩⟩
      · exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hx⟩, hgt⟩⟩
    obtain ⟨ab, hab_mem, hab_min⟩ :=
      Finset.exists_min_image P (fun xy => w xy.2 - w xy.1) hPne
    have hab' := Finset.mem_filter.mp hab_mem
    have haS : ab.1 ∈ S := (Finset.mem_product.mp hab'.1).1
    have hbS : ab.2 ∈ S := (Finset.mem_product.mp hab'.1).2
    have hab_lt : w ab.1 < w ab.2 := hab'.2
    have hab_ne : ab.1 ≠ ab.2 := fun h => ne_of_lt hab_lt (congrArg w h)
    let S' : Finset (Fin n) := (S.erase ab.1).erase ab.2
    have hS'card : S'.card = S.card - 2 := by
      have hb_in : ab.2 ∈ S.erase ab.1 := Finset.mem_erase.mpr ⟨hab_ne.symm, hbS⟩
      rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem haS]
      omega
    obtain ⟨p', q', R, hRS', hRcard, hpq_mem, hpq_disj, hpq_ne, hpq_gap⟩ :=
      ih S' (by omega)
    have hS'sub : S' ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have ha_notS' : ab.1 ∉ S' := fun h =>
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
    have hb_notS' : ab.2 ∉ S' := fun h => (Finset.mem_erase.mp h).1 rfl
    refine ⟨Fin.snoc p' ab.1, Fin.snoc q' ab.2, R, hRS'.trans hS'sub, by omega, ?_, ?_, ?_, ?_⟩
    · intro r
      refine Fin.lastCases ?_ (fun r' => ?_) r
      · simp only [Fin.snoc_last]
        exact ⟨haS, hbS, fun h => ha_notS' (hRS' h), fun h => hb_notS' (hRS' h), hab_lt⟩
      · simp only [Fin.snoc_castSucc]
        have h := hpq_mem r'
        exact ⟨hS'sub h.1, hS'sub h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    · intro r₁ r₂
      refine Fin.lastCases ?_ (fun r₁' => ?_) r₁
      · refine Fin.lastCases ?_ (fun r₂' => ?_) r₂
        · intro hne; exact (hne rfl).elim
        · intro _
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          have h := hpq_mem r₂'
          exact ⟨fun heq => ha_notS' (heq ▸ h.1),
            fun heq => hb_notS' (heq ▸ h.2.1),
            fun heq => ha_notS' (heq ▸ h.2.1)⟩
      · refine Fin.lastCases ?_ (fun r₂' => ?_) r₂
        · intro _
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          have h := hpq_mem r₁'
          exact ⟨fun heq => ha_notS' (heq ▸ h.1),
            fun heq => hb_notS' (heq ▸ h.2.1),
            fun heq => hb_notS' (heq ▸ h.1)⟩
        · intro hne
          simp only [Fin.snoc_castSucc]
          exact hpq_disj r₁' r₂' (fun h => hne (congrArg Fin.castSucc h))
    · intro r
      refine Fin.lastCases ?_ (fun r' => ?_) r
      · simpa using hab_ne
      · simpa using hpq_ne r'
    · intro r i hi j hj hij
      refine Fin.lastCases ?_ (fun r' => ?_) r
      · simp only [Fin.snoc_last]
        exact hab_min (i, j) (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hS'sub (hRS' hi), hS'sub (hRS' hj)⟩, hij⟩)
      · simp only [Fin.snoc_castSucc]
        exact hpq_gap r' i hi j hj hij

private lemma linear_weight_nestedChain {n m : ℕ} (hn : 2 ≤ n) (hm_lt : 2 * m < n)
    (hm_pow : (m + 1) * n ≤ 2 ^ m) (π : QVert n ≃ Fin (2 ^ n))
    (hlin : IsLinearWeightOrder π) :
    HasNestedChain (hypercube n) (fun v => (π v).val) (n - 2 * m) := by
  classical
  rcases hlin with ⟨w, hw_ord⟩
  let W : QVert n → ℝ := fun x => ∑ i : Fin n, w i * ((x i).val : ℝ)
  have hW_inj : Function.Injective W := by
    intro x y hxy
    by_contra hne
    have hπne : (π x).val ≠ (π y).val := fun h => hne (π.injective (Fin.ext h))
    rcases lt_or_gt_of_ne hπne with hlt | hgt
    · exact ne_of_lt ((hw_ord x y).mpr hlt) hxy
    · exact ne_of_gt ((hw_ord y x).mpr hgt) hxy
  -- Flip negative-weight coordinates via an XOR automorphism of Q_n
  let vneg : QVert n := fun i => if w i < 0 then 1 else 0
  let u : Fin n → ℝ := fun i => |w i|
  let U : QVert n → ℝ := fun x => ∑ i : Fin n, u i * ((x i).val : ℝ)
  let C0 : ℝ := ∑ i : Fin n, if w i < 0 then w i else 0
  have hWU : ∀ x : QVert n, W (xorVert vneg x) = C0 + U x := by
    intro x
    simp only [W, C0, U, u, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [xorVert, vneg]
    by_cases hneg : w i < 0
    · simp only [if_pos hneg, abs_of_neg hneg]
      rcases fin2_cases (x i) with hx | hx <;> simp [hx]
    · simp only [if_neg hneg, abs_of_nonneg (not_lt.mp hneg)]
      rcases fin2_cases (x i) with hx | hx <;> simp [hx]
  have hU_ord : ∀ x y : QVert n, U x < U y ↔ (π (xorVert vneg x)).val < (π (xorVert vneg y)).val := by
    intro x y
    have h1 := hw_ord (xorVert vneg x) (xorVert vneg y)
    change W (xorVert vneg x) < W (xorVert vneg y) ↔ _ at h1
    rw [← h1, hWU x, hWU y]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have hU_inj : Function.Injective U := by
    intro x y hxy
    have h1 : W (xorVert vneg x) = W (xorVert vneg y) := by rw [hWU x, hWU y, hxy]
    have h2 := hW_inj h1
    simpa [xorVert_involutive vneg _] using congrArg (xorVert vneg) h2
  have hu_pos : ∀ i : Fin n, 0 < u i := by
    intro i
    have hne : w i ≠ 0 := by
      intro h0
      have heq : U (flipBit 0 i) = U 0 := by
        simp only [U, u]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hji : j = i
        · subst hji; simp [h0]
        · simp [flipBit_apply_ne _ hji]
      have hflip := hU_inj heq
      exact flipBit_ne_self (0 : QVert n) i (congrFun hflip i)
    exact abs_pos.mpr hne
  have hu_inj : Function.Injective u := by
    intro i j hij
    by_contra hne
    have hUeq : U (flipBit 0 i) = U (flipBit 0 j) := by
      have hsingle : ∀ k : Fin n, U (flipBit 0 k) = u k := by
        intro k
        simp only [U]
        rw [Finset.sum_eq_single k]
        · simp [flipBit_apply_self]
        · intro l _ hlk
          simp [flipBit_apply_ne _ hlk]
        · intro hnot
          exact (hnot (Finset.mem_univ k)).elim
      rw [hsingle i, hsingle j, hij]
    have hflip := hU_inj hUeq
    have hi := congrFun hflip i
    rw [flipBit_apply_self, flipBit_apply_ne _ hne] at hi
    simp at hi
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    simp at hm_pow
    omega
  obtain ⟨p, q, R, _, hRcard, hpq_mem, hpq_disj, hpq_ne, hpq_gap⟩ :=
    greedy_pair_deletion u hu_inj m Finset.univ (by simp; omega)
  have hRcard_eq : R.card = n - 2 * m := by simpa using hRcard
  set s := n - 2 * m with hs_def
  by_cases hs1 : s ≤ 1
  · by_cases hs0 : s = 0
    · rw [hs0]; exact hasNestedChain_zero _ _
    · have hs_eq : s = 1 := by omega
      rw [hs_eq]
      let i0 : Fin n := ⟨0, by omega⟩
      have hadj : (hypercube n).Adj (xorVert vneg 0) (xorVert vneg (flipBit 0 i0)) :=
        (xorVert_adj_iff vneg _ _).mpr (hypercube_adj_flipBit 0 i0)
      have hUlt : U 0 < U (flipBit 0 i0) := by
        have h0eq : U 0 = 0 := by simp [U]
        have h1eq : U (flipBit 0 i0) = u i0 := by
          simp only [U]
          rw [Finset.sum_eq_single i0]
          · simp [flipBit_apply_self]
          · intro l _ hl; simp [flipBit_apply_ne _ hl]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        rw [h0eq, h1eq]
        exact hu_pos i0
      refine ⟨fun _ => xorVert vneg 0, fun _ => xorVert vneg (flipBit 0 i0),
        fun _ => hadj, fun i j hij => by fin_cases i; fin_cases j; omega,
        fun i j hij => by fin_cases i; fin_cases j; omega, fun _ => (hU_ord _ _).mp hUlt⟩
  · have hs2 : 2 ≤ R.card := by omega
    let PR : Finset (Fin n × Fin n) := (R ×ˢ R).filter fun xy => u xy.1 < u xy.2
    have hPRne : PR.Nonempty := by
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
      rcases lt_or_gt_of_ne (fun h => hxy (hu_inj h)) with hlt | hgt
      · exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hlt⟩⟩
      · exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hx⟩, hgt⟩⟩
    obtain ⟨dxy, hdxy_mem, hdxy_min⟩ :=
      Finset.exists_min_image PR (fun xy => u xy.2 - u xy.1) hPRne
    set δ : ℝ := u dxy.2 - u dxy.1 with hδ_def
    have hδ_pos : 0 < δ := by
      have h := (Finset.mem_filter.mp hdxy_mem).2
      linarith
    have hδ_le_R : ∀ i ∈ R, ∀ j ∈ R, u i < u j → δ ≤ u j - u i := fun i hi j hj hij =>
      hdxy_min (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hij⟩)
    have hpq_le_δ : ∀ r : Fin m, u (q r) - u (p r) ≤ δ := by
      intro r
      have h' := Finset.mem_filter.mp hdxy_mem
      have h1 := (Finset.mem_product.mp h'.1).1
      have h2 := (Finset.mem_product.mp h'.1).2
      exact hpq_gap r dxy.1 h1 dxy.2 h2 h'.2
    -- Build the 2^m base vertices by choosing p r or q r for each r : Fin m
    let mkV : (Fin m → Bool) → QVert n := fun c j =>
      if ∃ r : Fin m, (c r = false ∧ j = p r) ∨ (c r = true ∧ j = q r) then 1 else 0
    have hmkV_p : ∀ c (r : Fin m), mkV c (p r) = if c r = false then 1 else 0 := by
      intro c r
      dsimp [mkV]
      by_cases hcr : c r = false
      · rw [if_pos hcr, if_pos ⟨r, Or.inl ⟨hcr, rfl⟩⟩]
      · rw [if_neg hcr, if_neg]
        rintro ⟨r', ⟨h1, h2⟩ | ⟨_, h2⟩⟩
        · have : r = r' := by
            by_contra hne
            exact (hpq_disj r r' hne).1 h2
          subst this
          exact hcr h1
        · by_cases hrr : r = r'
          · subst hrr; exact hpq_ne r h2
          · exact (hpq_disj r r' hrr).2.2 h2
    have hmkV_q : ∀ c (r : Fin m), mkV c (q r) = if c r = true then 1 else 0 := by
      intro c r
      dsimp [mkV]
      by_cases hcr : c r = true
      · rw [if_pos hcr, if_pos ⟨r, Or.inr ⟨hcr, rfl⟩⟩]
      · rw [if_neg hcr, if_neg]
        rintro ⟨r', ⟨_, h2⟩ | ⟨h1, h2⟩⟩
        · by_cases hrr : r = r'
          · subst hrr; exact hpq_ne r h2.symm
          · exact (hpq_disj r' r (Ne.symm hrr)).2.2 h2.symm
        · have : r = r' := by
            by_contra hne
            exact (hpq_disj r r' hne).2.1 h2
          subst this
          exact hcr h1
    have hmkV_R : ∀ c, ∀ j ∈ R, mkV c j = 0 := by
      intro c j hj
      dsimp [mkV]
      rw [if_neg]
      rintro ⟨r, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
      · exact (hpq_mem r).2.2.1 hj
      · exact (hpq_mem r).2.2.2.1 hj
    have hmkV_inj : Function.Injective mkV := by
      intro c₁ c₂ heq
      funext r
      have hp := congrFun heq (p r)
      rw [hmkV_p c₁ r, hmkV_p c₂ r] at hp
      cases h1 : c₁ r <;> cases h2 : c₂ r <;> simp_all
    let Wmin : ℝ := ∑ r : Fin m, u (p r)
    have hU_mkV : ∀ c : Fin m → Bool,
        U (mkV c) = ∑ r : Fin m, if c r = false then u (p r) else u (q r) := by
      intro c
      let Pset : Finset (Fin n) := Finset.univ.image p
      let Qset : Finset (Fin n) := Finset.univ.image q
      have hPQ_disj : Disjoint Pset Qset := by
        rw [Finset.disjoint_left]
        intro x hxP hxQ
        rcases Finset.mem_image.mp hxP with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp hxQ with ⟨r₂, _, hEq⟩
        by_cases hrr : r₁ = r₂
        · subst hrr; exact hpq_ne r₁ hEq.symm
        · exact (hpq_disj r₁ r₂ hrr).2.2 hEq.symm
      have hp_inj : Function.Injective p := by
        intro r₁ r₂ heq
        by_contra hne
        exact (hpq_disj r₁ r₂ hne).1 heq
      have hq_inj : Function.Injective q := by
        intro r₁ r₂ heq
        by_contra hne
        exact (hpq_disj r₁ r₂ hne).2.1 heq
      have hU_split : U (mkV c) = ∑ j ∈ Pset ∪ Qset, u j * ((mkV c j).val : ℝ) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot => ?_
        have hzero : mkV c j = 0 := by
          dsimp [mkV]
          rw [if_neg]
          rintro ⟨r, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
          · exact hnot (Finset.mem_union_left _ (Finset.mem_image_of_mem p (Finset.mem_univ r)))
          · exact hnot (Finset.mem_union_right _ (Finset.mem_image_of_mem q (Finset.mem_univ r)))
        simp [hzero]
      rw [hU_split, Finset.sum_union hPQ_disj,
          Finset.sum_image (fun _ _ _ _ h => hp_inj h),
          Finset.sum_image (fun _ _ _ _ h => hq_inj h), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hmkV_p c r, hmkV_q c r]
      cases c r <;> simp
    have hU_bounds : ∀ c : Fin m → Bool, Wmin ≤ U (mkV c) ∧ U (mkV c) ≤ Wmin + (m : ℝ) * δ := by
      intro c
      rw [hU_mkV c]
      constructor
      · refine Finset.sum_le_sum fun r _ => ?_
        cases c r
        · simp
        · simp [(hpq_mem r).2.2.2.2.le]
      · have hle : (∑ r : Fin m, if c r = false then u (p r) else u (q r)) ≤
            ∑ r : Fin m, (u (p r) + δ) := by
          refine Finset.sum_le_sum fun r _ => ?_
          cases c r
          · simp; linarith
          · simp; linarith [hpq_le_δ r]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul] at hle
        exact hle
    -- Pigeonhole into m + 1 buckets of width m * δ / (m + 1) < δ
    have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    let L : ℝ := (m : ℝ) * δ / ((m : ℝ) + 1)
    have hL_pos : 0 < L := by positivity
    have hL_lt_δ : L < δ := by
      dsimp [L]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    let bucket : (Fin m → Bool) → Fin (m + 1) := fun c =>
      ⟨min m (Nat.floor ((U (mkV c) - Wmin) / L)), Nat.lt_succ_of_le (min_le_left _ _)⟩
    have hbucket_close : ∀ c₁ c₂ : Fin m → Bool,
        bucket c₁ = bucket c₂ → U (mkV c₁) ≤ U (mkV c₂) → U (mkV c₂) - U (mkV c₁) < δ := by
      intro c₁ c₂ hbeq hle
      have hk : min m (Nat.floor ((U (mkV c₁) - Wmin) / L)) =
          min m (Nat.floor ((U (mkV c₂) - Wmin) / L)) := congrArg Fin.val hbeq
      set k := min m (Nat.floor ((U (mkV c₁) - Wmin) / L))
      have hb1 := hU_bounds c₁
      have hb2 := hU_bounds c₂
      have hdiv1_nn : 0 ≤ (U (mkV c₁) - Wmin) / L := div_nonneg (by linarith) hL_pos.le
      have hdiv2_nn : 0 ≤ (U (mkV c₂) - Wmin) / L := div_nonneg (by linarith) hL_pos.le
      by_cases hkm : k < m
      · have hf1 : Nat.floor ((U (mkV c₁) - Wmin) / L) = k := by
          have : k = min m (Nat.floor ((U (mkV c₁) - Wmin) / L)) := rfl
          omega
        have hf2 : Nat.floor ((U (mkV c₂) - Wmin) / L) = k := by omega
        have hlo : (k : ℝ) ≤ (U (mkV c₁) - Wmin) / L := by
          rw [← hf1]; exact Nat.floor_le hdiv1_nn
        have hhi : (U (mkV c₂) - Wmin) / L < (k : ℝ) + 1 := by
          rw [← hf2]; exact Nat.lt_floor_add_one _
        have hlo' : (k : ℝ) * L ≤ U (mkV c₁) - Wmin := (le_div_iff₀ hL_pos).mp hlo
        have hhi' : U (mkV c₂) - Wmin < ((k : ℝ) + 1) * L := (div_lt_iff₀ hL_pos).mp hhi
        linarith
      · have hkeq : k = m := by omega
        have hf1 : m ≤ Nat.floor ((U (mkV c₁) - Wmin) / L) := by omega
        have hlo : (m : ℝ) ≤ (U (mkV c₁) - Wmin) / L :=
          le_trans (Nat.cast_le.mpr hf1) (Nat.floor_le hdiv1_nn)
        have hlo' : (m : ℝ) * L ≤ U (mkV c₁) - Wmin := (le_div_iff₀ hL_pos).mp hlo
        have hmL : ((m : ℝ) + 1) * L = (m : ℝ) * δ := by
          dsimp [L]
          field_simp
        linarith
    have hpig : (Finset.univ : Finset (Fin (m + 1))).card * s ≤
        (Finset.univ : Finset (Fin m → Bool)).card := by
      simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
      have hs_le_n : s ≤ n := by omega
      calc
        (m + 1) * s ≤ (m + 1) * n := Nat.mul_le_mul_left (m + 1) hs_le_n
        _ ≤ 2 ^ m := hm_pow
    obtain ⟨k₀, _, hk₀_card⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
      (fun (c : Fin m → Bool) _ => Finset.mem_univ (bucket c)) Finset.univ_nonempty hpig
    let F : Finset (Fin m → Bool) := Finset.univ.filter fun c => bucket c = k₀
    have hFcard : s ≤ F.card := hk₀_card
    -- Order s elements of F by strictly increasing U (mkV c), and R by strictly decreasing u
    let UF : Finset ℝ := F.image (fun c => U (mkV c))
    have hUFcard : UF.card = F.card :=
      Finset.card_image_of_injective F (hU_inj.comp hmkV_inj)
    let embF : Fin F.card ↪o ℝ := UF.orderEmbOfFin hUFcard
    have hF_pick : ∀ t : Fin s, ∃ c ∈ F, U (mkV c) = embF (Fin.castLE hFcard t) := by
      intro t
      have hmem : embF (Fin.castLE hFcard t) ∈ UF :=
        Finset.orderEmbOfFin_mem UF hUFcard (Fin.castLE hFcard t)
      rcases Finset.mem_image.mp hmem with ⟨c, hc, hce⟩
      exact ⟨c, hc, hce⟩
    choose cseq hcseq using hF_pick
    let UR : Finset ℝ := R.image u
    have hURcard : UR.card = s := by
      rw [Finset.card_image_of_injective R hu_inj, hRcard_eq]
    let embR : Fin s ↪o ℝ := UR.orderEmbOfFin hURcard
    have hR_pick : ∀ t : Fin s, ∃ j ∈ R, u j = embR (Fin.rev t) := by
      intro t
      have hmem : embR (Fin.rev t) ∈ UR :=
        Finset.orderEmbOfFin_mem UR hURcard (Fin.rev t)
      rcases Finset.mem_image.mp hmem with ⟨j, hj, hje⟩
      exact ⟨j, hj, hje⟩
    choose rseq hrseq using hR_pick
    have hU_flip : ∀ t : Fin s, U (flipBit (mkV (cseq t)) (rseq t)) =
        U (mkV (cseq t)) + u (rseq t) := by
      intro t
      have hzero : mkV (cseq t) (rseq t) = 0 := hmkV_R (cseq t) (rseq t) (hrseq t).1
      simp only [U]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (rseq t)),
          ← Finset.add_sum_erase Finset.univ (fun j => u j * ((mkV (cseq t) j).val : ℝ))
            (Finset.mem_univ (rseq t))]
      have hrest :
          (∑ j ∈ Finset.univ.erase (rseq t), u j * ((flipBit (mkV (cseq t)) (rseq t) j).val : ℝ)) =
          ∑ j ∈ Finset.univ.erase (rseq t), u j * ((mkV (cseq t) j).val : ℝ) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [flipBit_apply_ne _ (Finset.ne_of_mem_erase hj)]
      rw [hrest, flipBit_apply_self, hzero]
      simp
      ring
    refine ⟨fun t => xorVert vneg (mkV (cseq t)),
      fun t => xorVert vneg (flipBit (mkV (cseq t)) (rseq t)), ?_, ?_, ?_, ?_⟩
    · intro t
      exact (xorVert_adj_iff vneg _ _).mpr (hypercube_adj_flipBit _ _)
    · intro t₁ t₂ ht
      rw [← hU_ord, (hcseq t₁).2, (hcseq t₂).2]
      exact embF.lt_iff_lt.mpr ht
    · intro t₁ t₂ ht
      rw [← hU_ord, hU_flip t₁, hU_flip t₂]
      have hrev_lt : Fin.rev t₂ < Fin.rev t₁ := by
        simp only [Fin.lt_def, Fin.val_rev]
        omega
      have hu_lt : u (rseq t₂) < u (rseq t₁) := by
        rw [(hrseq t₁).2, (hrseq t₂).2]
        exact embR.lt_iff_lt.mpr hrev_lt
      have hgap : δ ≤ u (rseq t₁) - u (rseq t₂) :=
        hδ_le_R (rseq t₂) (hrseq t₂).1 (rseq t₁) (hrseq t₁).1 hu_lt
      have hU_lt : U (mkV (cseq t₁)) < U (mkV (cseq t₂)) := by
        rw [(hcseq t₁).2, (hcseq t₂).2]
        exact embF.lt_iff_lt.mpr ht
      have hclose : U (mkV (cseq t₂)) - U (mkV (cseq t₁)) < δ :=
        hbucket_close (cseq t₁) (cseq t₂)
          ((Finset.mem_filter.mp (hcseq t₁).1).2.trans (Finset.mem_filter.mp (hcseq t₂).1).2.symm)
          hU_lt.le
      linarith
    · intro t
      rw [← hU_ord, hU_flip t]
      linarith [hu_pos (rseq t)]

private lemma coset_block_nestedChain {n d : ℕ} (hd : d ≤ n) (hpow : n ≤ 2 ^ d)
    (L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n - d) → ZMod 2)) (hLsurj : Function.Surjective L)
    (π : QVert n ≃ Fin (2 ^ n))
    (hblock : ∀ x y x' y' : QVert n,
      L (fun i => ((x i).val : ZMod 2)) = L (fun i => ((x' i).val : ZMod 2)) →
      L (fun i => ((y i).val : ZMod 2)) = L (fun i => ((y' i).val : ZMod 2)) →
      L (fun i => ((x i).val : ZMod 2)) ≠ L (fun i => ((y i).val : ZMod 2)) →
      (π x).val < (π y).val → (π x').val < (π y').val) :
    HasNestedChain (hypercube n) (fun v => (π v).val) (n - d) := by
  classical
  let toZ2 : QVert n → (Fin n → ZMod 2) := fun x i => ((x i).val : ZMod 2)
  let fromZ2 : (Fin n → ZMod 2) → QVert n := fun v i => ⟨(v i).val, ZMod.val_lt (v i)⟩
  have hto_from : ∀ v : Fin n → ZMod 2, toZ2 (fromZ2 v) = v := by
    intro v
    funext i
    simp [toZ2, fromZ2]
  have hfrom_inj : Function.Injective fromZ2 :=
    Function.LeftInverse.injective hto_from
  have hto_flip : ∀ (x : QVert n) (i : Fin n),
      toZ2 (flipBit x i) = toZ2 x + Pi.single i (1 : ZMod 2) := by
    intro x i
    funext j
    by_cases hji : j = i
    · subst hji
      simp only [toZ2, flipBit_apply_self, Pi.add_apply, Pi.single_eq_same]
      rcases fin2_cases (x j) with hx | hx
      · simp [hx]
      · simp [hx]; decide
    · simp [toZ2, flipBit_apply_ne _ hji, Pi.single_eq_of_ne hji]
  let v0 : QVert n := π.symm ⟨0, Nat.two_pow_pos n⟩
  have hv0_min : (π v0).val = 0 := by simp [v0]
  let C0 : Finset (QVert n) := Finset.univ.filter fun x => L (toZ2 x) = L (toZ2 v0)
  have hC0_card : n - d ≤ C0.card := by
    have hker_card : Fintype.card (LinearMap.ker L) = 2 ^ d := by
      have hrn := LinearMap.finrank_range_add_finrank_ker L
      have hrange : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hLsurj
      rw [hrange, finrank_top, Module.finrank_pi, Module.finrank_pi,
          Fintype.card_fin, Fintype.card_fin] at hrn
      have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker L) = d := by omega
      have hcard := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker L)
      rw [hker_dim, ZMod.card] at hcard
      exact hcard
    let embK : LinearMap.ker L → QVert n := fun k => fromZ2 (toZ2 v0 + k.1)
    have hembK_inj : Function.Injective embK := by
      intro k₁ k₂ h
      have h1 := hfrom_inj h
      exact Subtype.ext (add_left_cancel h1)
    have himg_sub : Finset.univ.image embK ⊆ C0 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [embK, hto_from, map_add, LinearMap.mem_ker.mp k.2, add_zero]
    have hle : 2 ^ d ≤ C0.card := by
      calc
        2 ^ d = Fintype.card (LinearMap.ker L) := hker_card.symm
        _ = (Finset.univ.image embK).card := by
            rw [Finset.card_image_of_injective _ hembK_inj, Finset.card_univ]
        _ ≤ C0.card := Finset.card_le_card himg_sub
    omega
  -- Extract n - d coordinates whose images under L are linearly independent
  let imgSet : Set (Fin (n - d) → ZMod 2) := Set.range fun i : Fin n => L (Pi.single i (1 : ZMod 2))
  have hspan_img : Submodule.span (ZMod 2) imgSet = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨v, rfl⟩ := hLsurj y
    have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ZMod 2) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨Bset, hBsub, hBspan, hBind⟩ := exists_linearIndependent (ZMod 2) imgSet
  have hBspan_top : Submodule.span (ZMod 2) Bset = ⊤ := hBspan.trans hspan_img
  let b : Module.Basis Bset (ZMod 2) (Fin (n - d) → ZMod 2) :=
    Module.Basis.mk hBind (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hBspan_top])
  have hBfin_card : Bset.toFinset.card = n - d := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_pi] at h1
    simpa [Set.toFinset_card] using h1.symm
  have hBne0 : ∀ y ∈ Bset.toFinset, y ≠ 0 := by
    intro y hy
    have hyB : y ∈ Bset := Set.mem_toFinset.mp hy
    exact hBind.ne_zero ⟨y, hyB⟩
  have hB_pre : ∀ y : Bset.toFinset, ∃ i : Fin n, L (Pi.single i (1 : ZMod 2)) = y.1 := by
    intro y
    exact hBsub (Set.mem_toFinset.mp y.2)
  choose coordOf hcoordOf using hB_pre
  let destPos : Bset.toFinset → ℕ := fun y => (π (flipBit v0 (coordOf y))).val
  have hdest_inj : Function.Injective destPos := by
    intro y₁ y₂ heq
    have hfl := π.injective (Fin.ext heq)
    have hLfl := congrArg (fun z => L (toZ2 z)) hfl
    simp only [hto_flip, map_add, hcoordOf] at hLfl
    exact Subtype.ext (add_left_cancel hLfl)
  let destVals : Finset ℕ := Finset.univ.image destPos
  have hdest_card : destVals.card = n - d := by
    rw [Finset.card_image_of_injective _ hdest_inj, Finset.card_univ, Fintype.card_coe, hBfin_card]
  let embD : Fin (n - d) ↪o ℕ := destVals.orderEmbOfFin hdest_card
  have hD_pick : ∀ t : Fin (n - d), ∃ y : Bset.toFinset, destPos y = embD (Fin.rev t) := by
    intro t
    have hmem : embD (Fin.rev t) ∈ destVals :=
      Finset.orderEmbOfFin_mem destVals hdest_card (Fin.rev t)
    rcases Finset.mem_image.mp hmem with ⟨y, _, hy⟩
    exact ⟨y, hy⟩
  choose yseq hyseq using hD_pick
  let C0vals : Finset ℕ := C0.image (fun x => (π x).val)
  have hC0vals_card : C0vals.card = C0.card :=
    Finset.card_image_of_injective C0 (fun u v h => π.injective (Fin.ext h))
  let embA : Fin C0.card ↪o ℕ := C0vals.orderEmbOfFin hC0vals_card
  have hA_pick : ∀ t : Fin (n - d), ∃ x ∈ C0, (π x).val = embA (Fin.castLE hC0_card t) := by
    intro t
    have hmem : embA (Fin.castLE hC0_card t) ∈ C0vals :=
      Finset.orderEmbOfFin_mem C0vals hC0vals_card (Fin.castLE hC0_card t)
    rcases Finset.mem_image.mp hmem with ⟨x, hx, hxe⟩
    exact ⟨x, hx, hxe⟩
  choose aseq haseq using hA_pick
  refine ⟨aseq, fun t => flipBit (aseq t) (coordOf (yseq t)),
    fun t => hypercube_adj_flipBit _ _, ?_, ?_, ?_⟩
  · intro t₁ t₂ ht
    dsimp only
    rw [(haseq t₁).2, (haseq t₂).2]
    exact embA.lt_iff_lt.mpr ht
  · intro t₁ t₂ ht
    have hrev_lt : Fin.rev t₂ < Fin.rev t₁ := by
      simp only [Fin.lt_def, Fin.val_rev]
      omega
    have hdest_lt : (π (flipBit v0 (coordOf (yseq t₂)))).val <
        (π (flipBit v0 (coordOf (yseq t₁)))).val := by
      change destPos (yseq t₂) < destPos (yseq t₁)
      rw [hyseq t₁, hyseq t₂]
      exact embD.lt_iff_lt.mpr hrev_lt
    have hL1 : L (toZ2 (flipBit v0 (coordOf (yseq t₂)))) =
        L (toZ2 (flipBit (aseq t₂) (coordOf (yseq t₂)))) := by
      simp only [hto_flip, map_add, (Finset.mem_filter.mp (haseq t₂).1).2]
    have hL2 : L (toZ2 (flipBit v0 (coordOf (yseq t₁)))) =
        L (toZ2 (flipBit (aseq t₁) (coordOf (yseq t₁)))) := by
      simp only [hto_flip, map_add, (Finset.mem_filter.mp (haseq t₁).1).2]
    have hLne : L (toZ2 (flipBit v0 (coordOf (yseq t₂)))) ≠
        L (toZ2 (flipBit v0 (coordOf (yseq t₁)))) := by
      intro heq
      simp only [hto_flip, map_add, hcoordOf] at heq
      have hyeq : yseq t₂ = yseq t₁ := Subtype.ext (add_left_cancel heq)
      have hpos_eq : (π (flipBit v0 (coordOf (yseq t₂)))).val =
          (π (flipBit v0 (coordOf (yseq t₁)))).val := congrArg destPos hyeq
      omega
    exact hblock _ _ _ _ hL1 hL2 hLne hdest_lt
  · intro t
    have hLa : L (toZ2 v0) = L (toZ2 (aseq t)) :=
      (Finset.mem_filter.mp (haseq t).1).2.symm
    have hLb : L (toZ2 (flipBit v0 (coordOf (yseq t)))) =
        L (toZ2 (flipBit (aseq t) (coordOf (yseq t)))) := by
      simp only [hto_flip, map_add, hLa]
    have hLne : L (toZ2 v0) ≠ L (toZ2 (flipBit v0 (coordOf (yseq t)))) := by
      intro heq
      simp only [hto_flip, map_add, hcoordOf] at heq
      have h0 : (yseq t).1 = 0 := by
        have := congrArg (fun z => z - L (toZ2 v0)) heq
        simpa using this.symm
      exact hBne0 (yseq t).1 (yseq t).2 h0
    have hv0_lt : (π v0).val < (π (flipBit v0 (coordOf (yseq t)))).val := by
      rw [hv0_min]
      have hne : flipBit v0 (coordOf (yseq t)) ≠ v0 := by
        intro h
        exact hLne (congrArg (fun z => L (toZ2 z)) h.symm)
      have hπne : (π (flipBit v0 (coordOf (yseq t)))).val ≠ 0 := by
        intro h
        exact hne (π.injective (Fin.ext (h.trans hv0_min.symm)))
      omega
    exact hblock _ _ _ _ hLa hLb hLne hv0_lt

private lemma clog_two_bound_for_linear {n : ℕ} (hn : 21 ≤ n) :
    let m := 2 * Nat.clog 2 n
    2 * m < n ∧ (m + 1) * n ≤ 2 ^ m ∧ (2 * m : ℝ) ≤ 5 * Real.logb 2 n := by
  set k := Nat.clog 2 n with hk_def
  have hk5 : 5 ≤ k := by
    by_contra hlt
    have hk4 : k ≤ 4 := by omega
    have hle : n ≤ 2 ^ k := Nat.le_pow_clog (by omega) n
    have hpow4 : 2 ^ k ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) hk4
    norm_num at hpow4
    omega
  have h2k_le : 2 * k + 1 ≤ 2 ^ k := by
    have haux : ∀ j : ℕ, 3 ≤ j → 2 * j + 1 ≤ 2 ^ j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => norm_num
      | succ j hj ih =>
        rw [Nat.pow_succ]
        omega
    exact haux k (by omega)
  have h4k_lt : 4 * k < n := by
    by_cases hk5eq : k = 5
    · omega
    · have hk6 : 6 ≤ k := by omega
      have hlt_n : 2 ^ (k - 1) < n := by
        by_contra hge
        have hle' : n ≤ 2 ^ (k - 1) := by omega
        have hc : k ≤ k - 1 := Nat.clog_le_of_le_pow hle'
        omega
      have haux : ∀ j : ℕ, 6 ≤ j → 4 * j < 2 ^ (j - 1) := by
        intro j hj
        induction j, hj using Nat.le_induction with
        | base => norm_num
        | succ j hj ih =>
          have hsub : j + 1 - 1 = (j - 1) + 1 := by omega
          rw [hsub, Nat.pow_succ]
          omega
      exact lt_trans (haux k hk6) hlt_n
  have hpow_le : (2 * k + 1) * n ≤ 2 ^ (2 * k) := by
    have hle : n ≤ 2 ^ k := Nat.le_pow_clog (by omega) n
    calc
      (2 * k + 1) * n ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul h2k_le hle
      _ = 2 ^ (2 * k) := by rw [← Nat.pow_add, two_mul]
  have hlog_ge4 : (4 : ℝ) ≤ Real.logb 2 n := by
    have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 16 ≤ n)
    have hlog16 : Real.logb 2 (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
      ring
    rw [← hlog16]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) h16
  have hk_le_log : (k : ℝ) ≤ Real.logb 2 n + 1 := by
    have hpred_lt : (2 : ℝ) ^ (k - 1) < (n : ℝ) := by
      have hlt_nat : 2 ^ (k - 1) < n := by
        by_contra hge
        have hc : k ≤ k - 1 := Nat.clog_le_of_le_pow (by omega)
        omega
      exact_mod_cast hlt_nat
    have hlog_lt : ((k - 1 : ℕ) : ℝ) < Real.logb 2 n := by
      have hpow_eq : Real.logb 2 ((2 : ℝ) ^ (k - 1)) = ((k - 1 : ℕ) : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      rw [← hpow_eq]
      exact Real.logb_lt_logb (by norm_num) (by positivity) hpred_lt
    have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    linarith
  refine ⟨by omega, hpow_le, ?_⟩
  push_cast
  linarith

end StructuredOrderingClasses

def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧
    ∀ n : ℕ, N ≤ n → Even n →
      ∀ π : (Fin n → Fin 2) ≃ Fin (2 ^ n), (π 0).val = 0 →
        ¬ (∃ w : Fin n → ℝ, ∀ x y,
            (∑ i, w i * ((x i).val : ℝ)) < (∑ i, w i * ((y i).val : ℝ)) ↔
              (π x).val < (π y).val) →
        ¬ (∃ (d : ℕ) (_ : d ≤ n) (_ : n ≤ 2 ^ d)
            (L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n - d) → ZMod 2)),
            Function.Surjective L ∧ (d : ℝ) ≤ Real.logb 2 n + 1 ∧
            ∀ x y x' y',
              L (fun i => ((x i).val : ZMod 2)) = L (fun i => ((x' i).val : ZMod 2)) →
              L (fun i => ((y i).val : ZMod 2)) = L (fun i => ((y' i).val : ZMod 2)) →
              L (fun i => ((x i).val : ZMod 2)) ≠ L (fun i => ((y i).val : ZMod 2)) →
              (π x).val < (π y).val → (π x').val < (π y').val) →
        4 * (Finset.univ.filter fun p : (Fin n → Fin 2) × Fin n =>
              (π p.1).val < 2 ^ (n - 1) ∧
              2 ^ (n - 1) ≤
                (π (Function.update p.1 p.2 (if p.1 p.2 = 0 then 1 else 0))).val).card ≤
            n * 2 ^ (n - 1) →
        ∃ (m : ℕ) (a b : Fin m → (Fin n → Fin 2)),
          (n : ℝ) - C * Real.logb 2 n ≤ (m : ℝ) ∧
          (∀ i, (hypercube n).Adj (a i) (b i)) ∧
          StrictMono (fun i => (π (a i)).val) ∧
          StrictAnti (fun i => (π (b i)).val) ∧
          (∀ i, (π (a i)).val < (π (b i)).val)

def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧
    ∀ n : ℕ, N ≤ n → Even n →
      ∀ π : (Fin n → Fin 2) ≃ Fin (2 ^ n), (π 0).val = 0 →
        ¬ (∃ w : Fin n → ℝ, ∀ x y,
            (∑ i, w i * ((x i).val : ℝ)) < (∑ i, w i * ((y i).val : ℝ)) ↔
              (π x).val < (π y).val) →
        ¬ (∃ (d : ℕ) (_ : d ≤ n) (_ : n ≤ 2 ^ d)
            (L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n - d) → ZMod 2)),
            Function.Surjective L ∧ (d : ℝ) ≤ Real.logb 2 n + 1 ∧
            ∀ x y x' y',
              L (fun i => ((x i).val : ZMod 2)) = L (fun i => ((x' i).val : ZMod 2)) →
              L (fun i => ((y i).val : ZMod 2)) = L (fun i => ((y' i).val : ZMod 2)) →
              L (fun i => ((x i).val : ZMod 2)) ≠ L (fun i => ((y i).val : ZMod 2)) →
              (π x).val < (π y).val → (π x').val < (π y').val) →
        n * 2 ^ (n - 1) <
            4 * (Finset.univ.filter fun p : (Fin n → Fin 2) × Fin n =>
              (π p.1).val < 2 ^ (n - 1) ∧
              2 ^ (n - 1) ≤
                (π (Function.update p.1 p.2 (if p.1 p.2 = 0 then 1 else 0))).val).card →
        ∃ (m : ℕ) (a b : Fin m → (Fin n → Fin 2)),
          (n : ℝ) - C * Real.logb 2 n ≤ (m : ℝ) ∧
          (∀ i, (hypercube n).Adj (a i) (b i)) ∧
          StrictMono (fun i => (π (a i)).val) ∧
          StrictAnti (fun i => (π (b i)).val) ∧
          (∀ i, (π (a i)).val < (π (b i)).val)

theorem main : H1 → H2 → type_of% @OMA.S_hypercube_queue_number_logarithmic_deficit.main := by
  rintro ⟨C1, hC1pos, N1, hN1, hH1⟩ ⟨C2, hC2pos, N2, hN2, hH2⟩
  let C0 : ℝ := max (max C1 C2) 5
  have hC0_ge1 : C1 ≤ C0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC0_ge2 : C2 ≤ C0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC0_ge5 : 5 ≤ C0 := le_max_right _ _
  have hC0_pos : 0 < C0 := by linarith
  let N0 : ℕ := max (max N1 N2) 22
  have heven : ∀ n : ℕ, N0 ≤ n → Even n →
      (n : ℝ) - C0 * Real.logb 2 n ≤ (queueNumber (hypercube n) : ℝ) := by
    intro n hn hneven
    have hn21 : 21 ≤ n := by omega
    have hn2 : 2 ≤ n := by omega
    have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 n := by
      have h2le : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      rw [← Real.logb_self_eq_one (b := (2 : ℝ)) (by norm_num)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2le
    have hlog_nn : 0 ≤ Real.logb 2 n := by linarith
    by_cases hneg : (n : ℝ) - C0 * Real.logb 2 n ≤ 0
    · linarith [Nat.cast_nonneg (α := ℝ) (queueNumber (hypercube n))]
    · set m0 : ℕ := Nat.ceil ((n : ℝ) - C0 * Real.logb 2 n)
      have hm0_ge : (n : ℝ) - C0 * Real.logb 2 n ≤ (m0 : ℝ) := Nat.le_ceil _
      have hm0_le : m0 ≤ queueNumber (hypercube n) := by
        rw [hypercube_le_queueNumber_iff_normalized]
        intro π hπ0
        by_cases hlin : IsLinearWeightOrder π
        · obtain ⟨hmlt, hmpow, hmlog⟩ := clog_two_bound_for_linear hn21
          have hchain := linear_weight_nestedChain hn2 hmlt hmpow π hlin
          have hle_m0 : m0 ≤ n - 2 * (2 * Nat.clog 2 n) := by
            refine Nat.ceil_le.mpr ?_
            rw [Nat.cast_sub (by omega)]
            push_cast at hmlog ⊢
            nlinarith
          exact hasNestedChain_mono hle_m0 hchain
        · by_cases hcos : IsCosetBlockOrder π
          · rcases hcos with ⟨d, hd, hdpow, L, hLsurj, hdlog, hblock⟩
            have hchain := coset_block_nestedChain hd hdpow L hLsurj π hblock
            have hle_m0 : m0 ≤ n - d := by
              refine Nat.ceil_le.mpr ?_
              rw [Nat.cast_sub hd]
              nlinarith
            exact hasNestedChain_mono hle_m0 hchain
          · by_cases hcut :
                4 * (Finset.univ.filter fun p : (Fin n → Fin 2) × Fin n =>
                  (π p.1).val < 2 ^ (n - 1) ∧
                  2 ^ (n - 1) ≤
                    (π (Function.update p.1 p.2 (if p.1 p.2 = 0 then 1 else 0))).val).card ≤
                n * 2 ^ (n - 1)
            · obtain ⟨m, a, b, hm_ge, hadj, ha, hb, hab⟩ :=
                hH1 n (by omega) hneven π hπ0 hlin hcos hcut
              have hle_m0 : m0 ≤ m := Nat.ceil_le.mpr (by nlinarith)
              exact hasNestedChain_mono hle_m0 ⟨a, b, hadj, ha, hb, hab⟩
            · obtain ⟨m, a, b, hm_ge, hadj, ha, hb, hab⟩ :=
                hH2 n (by omega) hneven π hπ0 hlin hcos (by omega)
              have hle_m0 : m0 ≤ m := Nat.ceil_le.mpr (by nlinarith)
              exact hasNestedChain_mono hle_m0 ⟨a, b, hadj, ha, hb, hab⟩
      exact le_trans hm0_ge (Nat.cast_le.mpr hm0_le)
  refine ⟨C0 + 1, by linarith, N0 + 1, by omega, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 n := by
    have h2le : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    rw [← Real.logb_self_eq_one (b := (2 : ℝ)) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2le
  rcases Nat.even_or_odd n with hneven | hnodd
  · have h := heven n (by omega) hneven
    nlinarith
  · have hprev_even : Even (n - 1) := by
      rcases hnodd with ⟨k, rfl⟩
      exact ⟨k, by omega⟩
    have h := heven (n - 1) (by omega) hprev_even
    have hmono : (queueNumber (hypercube (n - 1)) : ℝ) ≤ (queueNumber (hypercube n) : ℝ) :=
      Nat.cast_le.mpr (queueNumber_hypercube_mono (by omega))
    have hlog_mono : Real.logb 2 ((n - 1 : ℕ) : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      refine Real.logb_le_logb_of_le (by norm_num) ?_ ?_
      · exact_mod_cast (by omega : 0 < n - 1)
      · exact_mod_cast (by omega : n - 1 ≤ n)
    have hsub_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [hsub_cast] at h hlog_mono
    nlinarith

end OMA.R_hypercube_queue_number_logarithmic_deficit_R1
