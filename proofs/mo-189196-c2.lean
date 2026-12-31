import OMAStatements.S_mo_189196_c2
import Mathlib

/-! Proof of mo-189196-c2. The poset `Pt` has exactly the two Priestley topologies `T u` and
`T v`: in any Priestley topology `L i → l`, `R i → r`, and `X i`, `Y i` tend to one common point
of `{u, v}` (cluster points, closed cones, and a clopen up-set separating `u` from `v`), so the
topology equals `T w` by compactness of `T w` and Hausdorffness. The swap of
`u` and `v` is an order automorphism carrying `T u` to `T v`. -/

namespace OMA.P_mo_189196_c2
open OMA.S_mo_189196_c2 Filter Topology

inductive Pt : Type
  | L (i : ℕ) | R (i : ℕ) | X (i : ℕ) | Y (i : ℕ) | l | r | u | v | A | B
  deriving DecidableEq

open Pt

/-- The order. Bottom part `L_i, l, A`, middle `u, v, X_i, Y_i`, top `R_i, r, B`. -/
def rel : Pt → Pt → Prop
  | L i, L j => i ≤ j
  | L _, l => True
  | L j, X i => j ≤ i
  | L j, Y i => j ≤ i + 1
  | L _, u => True
  | L _, v => True
  | L _, R _ => True
  | L _, r => True
  | L _, B => True
  | l, l => True
  | l, u => True
  | l, v => True
  | l, R _ => True
  | l, r => True
  | l, B => True
  | A, A => True
  | A, X _ => True
  | A, Y _ => True
  | A, u => True
  | A, v => True
  | A, R _ => True
  | A, r => True
  | A, B => True
  | u, u => True
  | u, R _ => True
  | u, r => True
  | u, B => True
  | v, v => True
  | v, R _ => True
  | v, r => True
  | v, B => True
  | X i, X j => i = j
  | X k, Y i => k = i ∨ k = i + 1
  | X i, R j => j ≤ i
  | X _, B => True
  | Y i, Y j => i = j
  | Y i, R j => j ≤ i
  | Y _, B => True
  | r, r => True
  | r, R _ => True
  | R i, R j => j ≤ i
  | B, B => True
  | _, _ => False

instance : PartialOrder Pt where
  le := rel
  le_refl a := by cases a <;> simp [rel]
  le_trans a b c := by
    cases a <;> cases b <;> cases c <;> simp [rel] <;> omega
  le_antisymm a b := by
    cases a <;> cases b <;> simp [rel] <;> omega

lemma le_def {a b : Pt} : a ≤ b ↔ rel a b := Iff.rfl

lemma cluster_L (z : Pt) (hL : ∀ j, L j ≤ z) (hz : z ≤ l) : z = l := by
  cases z with
  | L k => have := hL (k + 1); simp [le_def, rel] at this
  | l => rfl
  | _ => simp [le_def, rel] at hz

lemma cluster_R (z : Pt) (hR : ∀ j, z ≤ R j) (hz : r ≤ z) : z = r := by
  cases z with
  | R k => have := hR (k + 1); simp [le_def, rel] at this
  | r => rfl
  | _ => simp [le_def, rel] at hz

lemma cluster_mid (z : Pt) (hL : ∀ j, L j ≤ z) (hR : ∀ j, z ≤ R j) (hA : A ≤ z) (hB : z ≤ B) :
    z = u ∨ z = v := by
  cases z with
  | X k => have := hL (k + 1); simp [le_def, rel] at this
  | Y k => have := hL (k + 2); simp [le_def, rel] at this
  | u => left; rfl
  | v => right; rfl
  | A => have := hL 0; simp [le_def, rel] at this
  | B => have := hR 0; simp [le_def, rel] at this
  | _ => first | (simp [le_def, rel] at hA; done) | (simp [le_def, rel] at hB; done)

/-- The limit point of each sequence, for the topology where `X` and `Y` tend to `w`. -/
def lim (w : Pt) : Pt → Pt
  | L _ => l
  | R _ => r
  | X _ => w
  | Y _ => w
  | p => p

def idx : Pt → ℕ
  | L i => i
  | R i => i
  | X i => i
  | Y i => i
  | _ => 0

def IsSeq : Pt → Prop
  | L _ => True
  | R _ => True
  | X _ => True
  | Y _ => True
  | _ => False

/-- The tail threshold: `Y` tails start at `N`, the others at `N + 1`. -/
def th (N : ℕ) : Pt → ℕ
  | Y _ => N
  | _ => N + 1

/-- The topology in which `L i → l`, `R i → r`, `X i → w`, `Y i → w`, all else isolated. -/
def T (w : Pt) : TopologicalSpace Pt where
  IsOpen U := (l ∈ U → ∀ᶠ i in atTop, L i ∈ U) ∧ (r ∈ U → ∀ᶠ i in atTop, R i ∈ U) ∧
    (w ∈ U → ∀ᶠ i in atTop, X i ∈ U) ∧ (w ∈ U → ∀ᶠ i in atTop, Y i ∈ U)
  isOpen_univ := by simp
  isOpen_inter U V hU hV :=
    ⟨fun h => (hU.1 h.1).and (hV.1 h.2), fun h => (hU.2.1 h.1).and (hV.2.1 h.2),
      fun h => (hU.2.2.1 h.1).and (hV.2.2.1 h.2), fun h => (hU.2.2.2 h.1).and (hV.2.2.2 h.2)⟩
  isOpen_sUnion S hS := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rintro ⟨s, hs, hp⟩
      have := hS s hs
      first
        | exact (this.1 hp).mono fun i hi => ⟨s, hs, hi⟩
        | exact (this.2.1 hp).mono fun i hi => ⟨s, hs, hi⟩
        | exact (this.2.2.1 hp).mono fun i hi => ⟨s, hs, hi⟩
        | exact (this.2.2.2 hp).mono fun i hi => ⟨s, hs, hi⟩

lemma isOpen_T {w : Pt} {U : Set Pt} : IsOpen[T w] U ↔
    ((l ∈ U → ∀ᶠ i in atTop, L i ∈ U) ∧ (r ∈ U → ∀ᶠ i in atTop, R i ∈ U) ∧
    (w ∈ U → ∀ᶠ i in atTop, X i ∈ U) ∧ (w ∈ U → ∀ᶠ i in atTop, Y i ∈ U)) := Iff.rfl

lemma T_compact (w : Pt) (hw : w = u ∨ w = v) : @IsCompact Pt (T w) Set.univ := by
  let _ := T w
  rw [isCompact_iff_finite_subcover]
  intro ι U hU hcov
  classical
  have hc : ∀ p : Pt, ∃ i, p ∈ U i := fun p => by simpa using hcov (Set.mem_univ p)
  choose c hc using hc
  have hl := (isOpen_T.1 (hU (c l))).1 (hc l)
  have hr := (isOpen_T.1 (hU (c r))).2.1 (hc r)
  have hx := (isOpen_T.1 (hU (c w))).2.2.1 (hc w)
  have hy := (isOpen_T.1 (hU (c w))).2.2.2 (hc w)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hl.and (hr.and (hx.and hy)))
  let S : Finset Pt := (Finset.range N).image L ∪ (Finset.range N).image R ∪
    (Finset.range N).image X ∪ (Finset.range N).image Y ∪ {l, r, u, v, A, B}
  refine ⟨S.image c, fun p _ => ?_⟩
  simp only [Set.mem_iUnion]
  have key : ∀ q ∈ S, p ∈ U (c q) → ∃ i, ∃ (_ : i ∈ S.image c), p ∈ U i :=
    fun q hq hp => ⟨c q, Finset.mem_image_of_mem c hq, hp⟩
  have hwS : w ∈ S := by rcases hw with rfl | rfl <;> simp [S]
  cases p with
  | L i =>
    by_cases h : i < N
    · exact key (L i) (by simp [S, h]) (hc _)
    · exact key l (by simp [S]) (hN i (by omega)).1
  | R i =>
    by_cases h : i < N
    · exact key (R i) (by simp [S, h]) (hc _)
    · exact key r (by simp [S]) (hN i (by omega)).2.1
  | X i =>
    by_cases h : i < N
    · exact key (X i) (by simp [S, h]) (hc _)
    · exact key w hwS (hN i (by omega)).2.2.1
  | Y i =>
    by_cases h : i < N
    · exact key (Y i) (by simp [S, h]) (hc _)
    · exact key w hwS (hN i (by omega)).2.2.2
  | _ => exact key _ (by simp [S]) (hc _)

/-- The separating set: the up-set of `a` plus the late tails whose limit is above `a`. -/
def D (w a : Pt) (N : ℕ) : Set Pt := {p | a ≤ p ∨ (IsSeq p ∧ th N p ≤ idx p ∧ a ≤ lim w p)}

lemma key_up (w : Pt) (hw : w = u ∨ w = v) (N : ℕ) (p q : Pt) (hpq : p ≤ q) (hs : IsSeq p)
    (ht : th N p ≤ idx p) : lim w p ≤ q ∨ (IsSeq q ∧ th N q ≤ idx q ∧ lim w p ≤ lim w q) := by
  rcases hw with rfl | rfl <;> cases p <;> cases q <;>
    simp [le_def, rel, lim, IsSeq, th, idx] at hpq hs ht ⊢ <;> omega

lemma D_upper (w : Pt) (hw : w = u ∨ w = v) (a : Pt) (N : ℕ) : IsUpperSet (D w a N) := by
  intro p q hpq hp
  rcases hp with hp | ⟨hs, ht, ha⟩
  · exact Or.inl (le_trans hp hpq)
  · rcases key_up w hw N p q hpq hs ht with h | ⟨h1, h2, h3⟩
    · exact Or.inl (le_trans ha h)
    · exact Or.inr ⟨h1, h2, le_trans ha h3⟩

lemma notSeq (w : Pt) (hw : w = u ∨ w = v) : ¬ IsSeq w := by
  rcases hw with rfl | rfl <;> simp [IsSeq]

lemma notle_R (a : Pt) (h : ¬ a ≤ r) (i : ℕ) (hi : idx a < i) : ¬ a ≤ R i := by
  cases a <;> simp [le_def, rel, idx] at h hi ⊢ <;> omega

lemma notle_XY (w : Pt) (hw : w = u ∨ w = v) (a : Pt) (h : ¬ a ≤ w) (i : ℕ) (hi : idx a < i) :
    ¬ a ≤ X i ∧ ¬ a ≤ Y i := by
  rcases hw with rfl | rfl <;> cases a <;> simp [le_def, rel, idx] at h hi ⊢ <;> omega

lemma D_open (w : Pt) (hw : w = u ∨ w = v) (a : Pt) (N : ℕ) : IsOpen[T w] (D w a N) := by
  have hnw := notSeq w hw
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have ha : a ≤ l := h.resolve_right (by simp [IsSeq])
    exact eventually_atTop.2 ⟨N + 1, fun i hi => Or.inr ⟨trivial, hi, ha⟩⟩
  · have ha : a ≤ r := h.resolve_right (by simp [IsSeq])
    exact eventually_atTop.2 ⟨N + 1, fun i hi => Or.inr ⟨trivial, hi, ha⟩⟩
  · have ha : a ≤ w := h.resolve_right (fun h' => hnw h'.1)
    exact eventually_atTop.2 ⟨N + 1, fun i hi => Or.inr ⟨trivial, hi, ha⟩⟩
  · have ha : a ≤ w := h.resolve_right (fun h' => hnw h'.1)
    exact eventually_atTop.2 ⟨N, fun i hi => Or.inr ⟨trivial, hi, ha⟩⟩

lemma D_compl_open (w : Pt) (hw : w = u ∨ w = v) (a : Pt) (N : ℕ) :
    IsOpen[T w] (D w a N)ᶜ := by
  have hnw := notSeq w hw
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have ha : ¬ a ≤ l := fun ha => h (Or.inl ha)
    refine Filter.Eventually.of_forall fun i hi => ?_
    rcases hi with hi | ⟨-, -, hi⟩
    · exact ha (le_trans hi (by simp [le_def, rel]))
    · exact ha hi
  · have ha : ¬ a ≤ r := fun ha => h (Or.inl ha)
    refine eventually_atTop.2 ⟨idx a + 1, fun i hi hD => ?_⟩
    rcases hD with hD | ⟨-, -, hD⟩
    · exact notle_R a ha i (by omega) hD
    · exact ha hD
  · have ha : ¬ a ≤ w := fun ha => h (Or.inl ha)
    refine eventually_atTop.2 ⟨idx a + 1, fun i hi hD => ?_⟩
    rcases hD with hD | ⟨-, -, hD⟩
    · exact (notle_XY w hw a ha i (by omega)).1 hD
    · exact ha hD
  · have ha : ¬ a ≤ w := fun ha => h (Or.inl ha)
    refine eventually_atTop.2 ⟨idx a + 1, fun i hi hD => ?_⟩
    rcases hD with hD | ⟨-, -, hD⟩
    · exact (notle_XY w hw a ha i (by omega)).2 hD
    · exact ha hD

lemma th_gt (b : Pt) : idx b < th (idx b + 1) b := by cases b <;> simp [th, idx]

lemma T_priestley (w : Pt) (hw : w = u ∨ w = v) : IsPriestley (T w) := by
  refine ⟨T_compact w hw, fun a b hab => ⟨D w a (idx b + 1), D_open w hw a _,
    D_compl_open w hw a _, D_upper w hw a _, Or.inl le_rfl, ?_⟩⟩
  rintro (h | ⟨-, h, -⟩)
  · exact hab h
  · have := th_gt b; omega

section Any

variable [t : TopologicalSpace Pt] (h : IsPriestley t)
include h

lemma ici_closed (a : Pt) : IsClosed (Set.Ici a) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro b hb
  obtain ⟨U, -, hUc, hUup, haU, hbU⟩ := h.2 a b hb
  exact ⟨Uᶜ, fun x hx hax => hx (hUup hax haU), hUc, hbU⟩

lemma iic_closed (b : Pt) : IsClosed (Set.Iic b) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro a ha
  obtain ⟨U, hU, -, hUup, haU, hbU⟩ := h.2 a b ha
  exact ⟨U, fun x hx hxb => hbU (hUup hxb hx), hU, haU⟩

lemma compactSpace : CompactSpace Pt := ⟨h.1⟩

lemma t2 : T2Space Pt := by
  refine ⟨fun x y hxy => ?_⟩
  by_cases hle : x ≤ y
  · have hyx : ¬ y ≤ x := fun h' => hxy (le_antisymm hle h')
    obtain ⟨U, hU, hUc, -, hyU, hxU⟩ := h.2 y x hyx
    exact ⟨Uᶜ, U, hUc, hU, hxU, hyU, disjoint_compl_left⟩
  · obtain ⟨U, hU, hUc, -, hxU, hyU⟩ := h.2 x y hle
    exact ⟨U, Uᶜ, hU, hUc, hxU, hyU, disjoint_compl_right⟩

omit h in
lemma mem_of_cluster {F : Filter ℕ} {s : ℕ → Pt} {z : Pt} {C : Set Pt} (hz : MapClusterPt z F s)
    (hC : IsClosed C) (hev : ∀ᶠ i in F, s i ∈ C) : z ∈ C := by
  by_contra hzC
  have := (mapClusterPt_iff_frequently.1 hz) Cᶜ (hC.isOpen_compl.mem_nhds hzC)
  obtain ⟨i, h1, h2⟩ := (this.and_eventually hev).exists
  exact h1 h2

lemma tendsto_L : Tendsto L atTop (𝓝 l) := by
  haveI := compactSpace h
  refine tendsto_nhds_of_unique_mapClusterPt fun z hz => cluster_L z (fun j => ?_) ?_
  · exact mem_of_cluster hz (ici_closed h _)
      (eventually_atTop.2 ⟨j, fun i hi => show j ≤ i from hi⟩)
  · exact mem_of_cluster hz (iic_closed h _) (Eventually.of_forall fun i => trivial)

lemma tendsto_R : Tendsto R atTop (𝓝 r) := by
  haveI := compactSpace h
  refine tendsto_nhds_of_unique_mapClusterPt fun z hz => cluster_R z (fun j => ?_) ?_
  · exact mem_of_cluster hz (iic_closed h _)
      (eventually_atTop.2 ⟨j, fun i hi => show j ≤ i from hi⟩)
  · exact mem_of_cluster hz (ici_closed h _) (Eventually.of_forall fun i => trivial)

lemma cluster_seq (s : ℕ → Pt) (hL : ∀ j, ∀ᶠ i in atTop, L j ≤ s i)
    (hR : ∀ j, ∀ᶠ i in atTop, s i ≤ R j) (hA : ∀ i, A ≤ s i) (hB : ∀ i, s i ≤ B) :
    ∀ z, MapClusterPt z atTop s → z = u ∨ z = v := fun z hz =>
  cluster_mid z (fun j => mem_of_cluster hz (ici_closed h _) (hL j))
    (fun j => mem_of_cluster hz (iic_closed h _) (hR j))
    (mem_of_cluster hz (ici_closed h _) (Eventually.of_forall hA))
    (mem_of_cluster hz (iic_closed h _) (Eventually.of_forall hB))

lemma tend_of {F : Filter ℕ} (hF : F ≤ atTop) (s : ℕ → Pt) {y y' : Pt}
    (hcl : ∀ z, MapClusterPt z atTop s → z = y ∨ z = y') {C : Set Pt} (hC : IsClosed C)
    (hev : ∀ᶠ i in F, s i ∈ C) (hy' : y' ∉ C) : Tendsto s F (𝓝 y) := by
  haveI := compactSpace h
  exact tendsto_nhds_of_unique_mapClusterPt fun z hz =>
    (hcl z (hz.mono hF)).resolve_right fun e => hy' (e ▸ mem_of_cluster hz hC hev)

lemma clX : ∀ z, MapClusterPt z atTop X → z = u ∨ z = v :=
  cluster_seq h X (fun j => eventually_atTop.2 ⟨j, fun i hi => show j ≤ i from hi⟩)
    (fun j => eventually_atTop.2 ⟨j, fun i hi => show j ≤ i from hi⟩)
    (fun _ => trivial) (fun _ => trivial)

lemma clY : ∀ z, MapClusterPt z atTop Y → z = u ∨ z = v :=
  cluster_seq h Y (fun j => eventually_atTop.2 ⟨j, fun i hi => show j ≤ i + 1 by omega⟩)
    (fun j => eventually_atTop.2 ⟨j, fun i hi => show j ≤ i from hi⟩)
    (fun _ => trivial) (fun _ => trivial)

lemma clX1 : ∀ z, MapClusterPt z atTop (fun i => X (i + 1)) → z = u ∨ z = v :=
  cluster_seq h _ (fun j => eventually_atTop.2 ⟨j, fun i hi => show j ≤ i + 1 by omega⟩)
    (fun j => eventually_atTop.2 ⟨j, fun i hi => show j ≤ i + 1 by omega⟩)
    (fun _ => trivial) (fun _ => trivial)


/-- For a clopen up-set `U ∋ u` missing `v`, `s i` and `Y i` eventually agree on `U`. -/
lemma link {U : Set Pt} (hU : IsOpen U) (hUc : IsOpen Uᶜ) (hUup : IsUpperSet U)
    (huU : u ∈ U) (hvU : v ∉ U) (s : ℕ → Pt) (hcl : ∀ z, MapClusterPt z atTop s → z = u ∨ z = v)
    (hsY : ∀ i, s i ≤ Y i) : ∀ᶠ i in atTop, (s i ∈ U ↔ Y i ∈ U) := by
  by_contra hne
  rw [Filter.not_eventually] at hne
  haveI := Filter.frequently_iff_neBot.1 hne
  set F := atTop ⊓ 𝓟 {i | ¬ (s i ∈ U ↔ Y i ∈ U)}
  have hF : F ≤ atTop := inf_le_left
  have hS : ∀ᶠ i in F, ¬ (s i ∈ U ↔ Y i ∈ U) := mem_inf_of_right (mem_principal_self _)
  have hS2 : ∀ᶠ i in F, s i ∈ Uᶜ ∧ Y i ∈ U := hS.mono fun i hi => by
    by_cases hs : s i ∈ U
    · exact absurd ⟨fun _ => hUup (hsY i) hs, fun _ => hs⟩ hi
    · exact ⟨hs, by tauto⟩
  have hUcl : IsClosed U := isOpen_compl_iff.1 hUc
  have h1 : Tendsto s F (𝓝 v) := tend_of h hF s (fun z hz => (hcl z hz).symm)
    hU.isClosed_compl (hS2.mono fun i hi => hi.1) (fun h' => h' huU)
  have h2 : Tendsto Y F (𝓝 u) := tend_of h hF Y (clY h) hUcl (hS2.mono fun i hi => hi.2) hvU
  have hvu : ¬ v ≤ u := by simp [le_def, rel]
  obtain ⟨D, hD, hDc, hDup, hvD, huD⟩ := h.2 v u hvu
  have e1 := h1 (hD.mem_nhds hvD)
  have e2 := h2 (hDc.mem_nhds huD)
  obtain ⟨i, hi1, hi2⟩ := ((show ∀ᶠ i in F, s i ∈ D from e1).and
    (show ∀ᶠ i in F, Y i ∈ Dᶜ from e2)).exists
  exact hi2 (hDup (hsY i) hi1)

lemma forced : ∃ w, (w = u ∨ w = v) ∧ Tendsto X atTop (𝓝 w) ∧ Tendsto Y atTop (𝓝 w) := by
  have huv : ¬ u ≤ v := by simp [le_def, rel]
  obtain ⟨U, hU, hUc, hUup, huU, hvU⟩ := h.2 u v huv
  have hUcl : IsClosed U := isOpen_compl_iff.1 hUc
  have e1 := link h hU hUc hUup huU hvU X (clX h) (fun i => show i = i ∨ i = i + 1 from Or.inl rfl)
  have e2 := link h hU hUc hUup huU hvU (fun i => X (i + 1)) (clX1 h)
    (fun i => show i + 1 = i ∨ i + 1 = i + 1 from Or.inr rfl)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (e1.and e2)
  have hconst : ∀ i, N ≤ i → (X i ∈ U ↔ X N ∈ U) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact Iff.rfl
    | succ k hk ih =>
      have := hN k hk
      exact (this.2.trans this.1.symm).trans ih
  by_cases hXN : X N ∈ U
  · have hX : ∀ᶠ i in atTop, X i ∈ U := eventually_atTop.2 ⟨N, fun i hi => (hconst i hi).2 hXN⟩
    have hY : ∀ᶠ i in atTop, Y i ∈ U :=
      eventually_atTop.2 ⟨N, fun i hi => (hN i hi).1.1 ((hconst i hi).2 hXN)⟩
    exact ⟨u, Or.inl rfl, tend_of h le_rfl X (clX h) hUcl hX hvU,
      tend_of h le_rfl Y (clY h) hUcl hY hvU⟩
  · have hX : ∀ᶠ i in atTop, X i ∈ Uᶜ :=
      eventually_atTop.2 ⟨N, fun i hi hXi => hXN ((hconst i hi).1 hXi)⟩
    have hY : ∀ᶠ i in atTop, Y i ∈ Uᶜ :=
      eventually_atTop.2 ⟨N, fun i hi hYi => hXN ((hconst i hi).1 ((hN i hi).1.2 hYi))⟩
    exact ⟨v, Or.inr rfl, tend_of h le_rfl X (fun z hz => (clX h z hz).symm)
        hU.isClosed_compl hX (fun h' => h' huU),
      tend_of h le_rfl Y (fun z hz => (clY h z hz).symm) hU.isClosed_compl hY
        (fun h' => h' huU)⟩

end Any

lemma classify (t : TopologicalSpace Pt) (h : IsPriestley t) : t = T u ∨ t = T v := by
  obtain ⟨w, hw, hX, hY⟩ := @forced t h
  have hL := @tendsto_L t h
  have hR := @tendsto_R t h
  have hle : ∀ U, IsOpen[t] U → IsOpen[T w] U := fun U hU =>
    ⟨fun hl => hL (@IsOpen.mem_nhds Pt t _ _ hU hl), fun hr => hR (@IsOpen.mem_nhds Pt t _ _ hU hr),
      fun hw' => hX (@IsOpen.mem_nhds Pt t _ _ hU hw'),
      fun hw' => hY (@IsOpen.mem_nhds Pt t _ _ hU hw')⟩
  have hge : ∀ U, IsOpen[T w] U → IsOpen[t] U := by
    intro U hU
    have hK : @IsCompact Pt (T w) Uᶜ :=
      @IsCompact.of_isClosed_subset Pt (T w) _ _ (T_compact w hw)
        (@isClosed_compl_iff Pt (T w) U |>.2 hU) (Set.subset_univ _)
    have hcont : Continuous[T w, t] id := (@continuous_def Pt Pt (T w) t id).2 hle
    have hK' : @IsCompact Pt t (id '' Uᶜ) := @IsCompact.image Pt Pt (T w) t _ id hK hcont
    rw [Set.image_id] at hK'
    have : @T2Space Pt t := @t2 t h
    have hcl : IsClosed[t] Uᶜ := @IsCompact.isClosed Pt t this _ hK'
    exact (@isClosed_compl_iff Pt t U).1 hcl
  have heq : t = T w := le_antisymm (TopologicalSpace.le_def.2 hge) (TopologicalSpace.le_def.2 hle)
  rcases hw with rfl | rfl
  · exact Or.inl heq
  · exact Or.inr heq

lemma T_ne : T u ≠ T v := by
  intro heq
  have h1 : IsOpen[T v] ({u} : Set Pt) := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp at h
  rw [← heq] at h1
  obtain ⟨i, hi⟩ := ((isOpen_T.1 h1).2.2.1 rfl).exists
  simp at hi

/-- The swap of `u` and `v`. -/
def sw : Pt → Pt
  | u => v
  | v => u
  | p => p

lemma sw_sw (p : Pt) : sw (sw p) = p := by cases p <;> rfl

lemma sw_le (a b : Pt) : sw a ≤ sw b ↔ a ≤ b := by
  cases a <;> cases b <;> simp [sw, le_def, rel]

def swIso : Pt ≃o Pt where
  toFun := sw
  invFun := sw
  left_inv := sw_sw
  right_inv := sw_sw
  map_rel_iff' := sw_le _ _

lemma sw_cont (w : Pt) : Continuous[T w, T (sw w)] sw := by
  refine (@continuous_def Pt Pt (T w) (T (sw w)) sw).2 fun U hU => ?_
  obtain ⟨h1, h2, h3, h4⟩ := isOpen_T.1 hU
  exact ⟨h1, h2, h3, h4⟩

lemma iso_refl (t : TopologicalSpace Pt) : IsoPriestley t t :=
  ⟨OrderIso.refl Pt, @continuous_id Pt t, @continuous_id Pt t⟩

lemma iso_uv : IsoPriestley (T u) (T v) := ⟨swIso, sw_cont u, sw_cont v⟩

lemma iso_vu : IsoPriestley (T v) (T u) := ⟨swIso, sw_cont v, sw_cont u⟩

theorem main_stmt : ∃ (P : Type) (_ : PartialOrder P),
    (∃ t s : TopologicalSpace P, IsPriestley t ∧ IsPriestley s ∧ t ≠ s) ∧
    (∀ t s : TopologicalSpace P, IsPriestley t → IsPriestley s → IsoPriestley t s) := by
  refine ⟨Pt, inferInstance, ⟨T u, T v, T_priestley u (Or.inl rfl), T_priestley v (Or.inr rfl),
    T_ne⟩, fun t s ht hs => ?_⟩
  rcases classify t ht with rfl | rfl <;> rcases classify s hs with rfl | rfl
  · exact iso_refl _
  · exact iso_uv
  · exact iso_vu
  · exact iso_refl _

end OMA.P_mo_189196_c2

theorem OMA.solution : type_of% @OMA.S_mo_189196_c2.main :=
  OMA.P_mo_189196_c2.main_stmt
