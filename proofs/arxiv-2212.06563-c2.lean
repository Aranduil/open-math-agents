import OMAStatements.S_arxiv_2212_06563_c2
import Mathlib

namespace OMA.PCF

open Finset OMA.S_arxiv_2212_06563_c2

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ}

/-! ### Colorings of a vertex set -/

/-- Neighbors of `v` inside `S`. -/
def N (S : Finset V) (v : V) : Finset V := S.filter fun u => G.Adj v u

/-- `f` is proper on `S`. -/
def Pr (f : V → Fin c) (S : Finset V) : Prop := ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v

/-- Some neighbor of `v` in `S` has a color that no other neighbor in `S` has. -/
def Uni (f : V → Fin c) (S : Finset V) (v : V) : Prop :=
  ∃ u ∈ N G S v, ∀ w ∈ N G S v, f w = f u → w = u

open Classical in
/-- Colors a new neighbor of `v` has to avoid so that `v` sees a unique color afterwards. -/
noncomputable def gd (f : V → Fin c) (S : Finset V) (v : V) : Finset (Fin c) :=
  if h : Uni G f S v then {f h.choose} else (N G S v).image f

open Classical in
/-- Number of colors to avoid for `v`, at least one. -/
noncomputable def ga (f : V → Fin c) (S : Finset V) (v : V) : ℕ :=
  if Uni G f S v then 1 else max 1 ((N G S v).image f).card

variable {G}

theorem mem_N {S : Finset V} {v u : V} : u ∈ N G S v ↔ u ∈ S ∧ G.Adj v u := by simp [N]

theorem gd_card (f : V → Fin c) (S : Finset V) (v : V) : (gd G f S v).card ≤ ga G f S v := by
  unfold gd ga
  split_ifs with h
  · simp
  · exact le_max_right _ _

theorem ga_uni {f : V → Fin c} {S : Finset V} {v : V} (h : Uni G f S v) : ga G f S v = 1 := by
  simp [ga, h]

/-- A vertex without a unique color sees every color at least twice. -/
theorem image_half {f : V → Fin c} {S : Finset V} {v : V} (h : ¬ Uni G f S v) :
    2 * ((N G S v).image f).card ≤ (N G S v).card := by
  rw [card_eq_sum_card_image f (N G S v), mul_comm, ← smul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun a ha => ?_
  obtain ⟨u, hu, rfl⟩ := mem_image.1 ha
  by_contra h1
  refine h ⟨u, hu, fun w hw e => ?_⟩
  have h2 : (filter (fun x => f x = f u) (N G S v)).card ≤ 1 := by omega
  exact card_le_one.1 h2 w (mem_filter.2 ⟨hw, e⟩) u (mem_filter.2 ⟨hu, rfl⟩)

theorem ga_le_half (f : V → Fin c) (S : Finset V) (v : V) :
    ga G f S v ≤ max 1 ((N G S v).card / 2) := by
  by_cases h : Uni G f S v
  · rw [ga_uni h]; exact le_max_left _ _
  · have := image_half h
    rw [ga, if_neg h]
    omega

theorem ga_small {f : V → Fin c} {S : Finset V} {v : V} (h : (N G S v).card ≤ 3) :
    ga G f S v ≤ 1 := by
  have := ga_le_half (G := G) f S v
  omega

theorem N_insert_adj {S : Finset V} {v x : V} (h : G.Adj v x) :
    N G (insert x S) v = insert x (N G S v) := by
  ext u; simp only [mem_N, mem_insert]
  constructor
  · rintro ⟨rfl | h1, h2⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨h1, h2⟩
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨Or.inl rfl, h⟩
    · exact ⟨Or.inr h1, h2⟩

theorem N_insert_not {S : Finset V} {v x : V} (h : ¬ G.Adj v x) :
    N G (insert x S) v = N G S v := by
  ext u; simp only [mem_N, mem_insert]
  constructor
  · rintro ⟨rfl | h1, h2⟩
    · exact absurd h2 h
    · exact ⟨h1, h2⟩
  · exact fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩

theorem N_self (S : Finset V) (x : V) : N G (insert x S) x = N G S x := N_insert_not (G.loopless.irrefl x)

theorem N_mono {S T : Finset V} (h : S ⊆ T) (v : V) : N G S v ⊆ N G T v :=
  filter_subset_filter _ h

/-- Uniqueness only depends on the colors of the neighbors. -/
theorem uni_congr {f g : V → Fin c} {S T : Finset V} {v : V} (h : N G S v = N G T v)
    (e : ∀ u ∈ N G S v, f u = g u) : Uni G f S v ↔ Uni G g T v := by
  unfold Uni
  rw [← h]
  constructor
  · rintro ⟨u, hu, h1⟩
    exact ⟨u, hu, fun w hw h2 => h1 w hw (by rw [e w hw, e u hu, h2])⟩
  · rintro ⟨u, hu, h1⟩
    exact ⟨u, hu, fun w hw h2 => h1 w hw (by rw [← e w hw, ← e u hu, h2])⟩

theorem upd_ne {f : V → Fin c} {S : Finset V} {x : V} {k : Fin c} (hx : x ∉ S) {u : V}
    (hu : u ∈ S) : Function.update f x k u = f u :=
  Function.update_of_ne (by rintro rfl; exact hx hu) _ _

theorem uni_keep {f : V → Fin c} {S : Finset V} {v x : V} {k : Fin c} (hx : x ∉ S)
    (h : ¬ G.Adj v x) : Uni G (Function.update f x k) (insert x S) v ↔ Uni G f S v := by
  refine uni_congr (N_insert_not h) fun u hu => ?_
  rw [N_insert_not h] at hu
  exact upd_ne hx (mem_N.1 hu).1

/-- Coloring a neighbor of `v` outside `gd` gives `v` a unique color. -/
theorem uni_step {f : V → Fin c} {S : Finset V} {v x : V} {k : Fin c} (hx : x ∉ S)
    (h : G.Adj v x) (hk : k ∉ gd G f S v) : Uni G (Function.update f x k) (insert x S) v := by
  unfold gd at hk
  rw [Uni, N_insert_adj h]
  have hs : ∀ u ∈ N G S v, Function.update f x k u = f u := fun u hu => upd_ne hx (mem_N.1 hu).1
  split_ifs at hk with h1
  · obtain ⟨h2, h3⟩ := h1.choose_spec
    refine ⟨h1.choose, mem_insert_of_mem h2, fun w hw e => ?_⟩
    rw [hs _ h2] at e
    rcases mem_insert.1 hw with rfl | hw
    · rw [Function.update_self] at e
      exact absurd (mem_singleton.2 e) hk
    · rw [hs _ hw] at e; exact h3 w hw e
  · refine ⟨x, mem_insert_self _ _, fun w hw e => ?_⟩
    rcases mem_insert.1 hw with rfl | hw
    · rfl
    · rw [hs _ hw, Function.update_self] at e
      exact absurd (mem_image.2 ⟨w, hw, e⟩) hk

theorem pr_step {f : V → Fin c} {S : Finset V} {x : V} {k : Fin c} (hx : x ∉ S) (hf : Pr G f S)
    (hk : k ∉ (N G S x).image f) : Pr G (Function.update f x k) (insert x S) := by
  have key : ∀ v ∈ S, G.Adj x v → k ≠ f v := fun v hv h e =>
    hk (mem_image.2 ⟨v, mem_N.2 ⟨hv, h⟩, e.symm⟩)
  intro u hu v hv h
  rcases mem_insert.1 hu with rfl | hu' <;> rcases mem_insert.1 hv with rfl | hv'
  · exact absurd h (G.loopless.irrefl _)
  · rw [Function.update_self, upd_ne hx hv']; exact key _ hv' h
  · rw [Function.update_self, upd_ne hx hu']; exact (key _ hu' h.symm).symm
  · rw [upd_ne hx hu', upd_ne hx hv']; exact hf u hu' v hv' h

theorem pick (F : Finset (Fin c)) (h : F.card < c) : ∃ k, k ∉ F := by
  by_contra h1
  push_neg at h1
  have : F = univ := eq_univ_iff_forall.2 h1
  rw [this] at h; simp at h

/-- Two neighbors of different colors among at most three give a unique color. -/
theorem uni_of_two {f : V → Fin c} {S : Finset V} {v p q : V} (h : (N G S v).card ≤ 3)
    (hp : p ∈ N G S v) (hq : q ∈ N G S v) (e : f p ≠ f q) : Uni G f S v := by
  by_contra h1
  have h2 := image_half h1
  have h3 : 2 ≤ ((N G S v).image f).card := by
    rw [← card_pair e]
    refine card_le_card fun a ha => ?_
    rcases mem_insert.1 ha with rfl | ha
    · exact mem_image_of_mem _ hp
    · rw [mem_singleton.1 ha]; exact mem_image_of_mem _ hq
  omega

/-- Vertices of small degree can be colored last. -/
theorem fill {A : Finset V} {f : V → Fin c} (hf : Pr G f A) (L : Finset V) : Disjoint A L →
    (∀ l ∈ L, (N G (A ∪ L) l).card + ∑ w ∈ N G A l, ga G f A w < c) →
    ∃ f' : V → Fin c, (∀ a ∈ A, f' a = f a) ∧ Pr G f' (A ∪ L) ∧
      ∀ w ∈ A, (Uni G f A w ∨ (N G L w).Nonempty) → Uni G f' (A ∪ L) w := by
  induction L using Finset.induction_on with
  | empty =>
    intro _ _
    refine ⟨f, fun _ _ => rfl, by simpa using hf, fun w _ h => ?_⟩
    rcases h with h | h
    · simpa using h
    · simp [N] at h
  | insert x L hx ih =>
    intro hd hc
    rw [disjoint_insert_right] at hd
    obtain ⟨f', h1, h2, h3⟩ := ih hd.2 fun l hl => lt_of_le_of_lt (Nat.add_le_add_right
      (card_le_card (N_mono (union_subset_union_right (subset_insert _ _)) l)) _)
      (hc l (mem_insert_of_mem hl))
    have hxS : x ∉ A ∪ L := by simp [hx, hd.1]
    have hga : ∀ w ∈ A, (gd G f' (A ∪ L) w).card ≤ ga G f A w := by
      intro w hw
      by_cases hu : Uni G f A w ∨ (N G L w).Nonempty
      · refine (gd_card _ _ _).trans ?_
        rw [ga_uni (h3 w hw hu), ga]
        split_ifs
        · exact le_rfl
        · exact le_max_left _ _
      · push_neg at hu
        have e : N G (A ∪ L) w = N G A w := by
          have : N G (A ∪ L) w = N G A w ∪ N G L w := filter_union _ _ _
          rw [this, hu.2, union_empty]
        have e2 : ∀ u ∈ N G (A ∪ L) w, f' u = f u := fun u hu => by
          rw [e] at hu; exact h1 u (mem_N.1 hu).1
        have e3 : ¬ Uni G f' (A ∪ L) w := fun h => hu.1 ((uni_congr e e2).1 h)
        rw [gd, dif_neg e3, ga, if_neg hu.1, image_congr e2, e]
        exact le_max_right _ _
    have hN : N G (A ∪ insert x L) x = N G (A ∪ L) x := by rw [union_insert, N_self]
    obtain ⟨k, hk⟩ := pick ((N G (A ∪ L) x).image f' ∪
      (N G A x).biUnion fun w => gd G f' (A ∪ L) w) (by
        refine lt_of_le_of_lt (card_union_le _ _) (lt_of_le_of_lt ?_ (hc x (mem_insert_self _ _)))
        rw [hN]
        exact add_le_add card_image_le (card_biUnion_le.trans
          (sum_le_sum fun w hw => hga w (mem_N.1 hw).1)))
    rw [mem_union, not_or, mem_biUnion] at hk
    rw [union_insert]
    refine ⟨Function.update f' x k, fun a ha => ?_, pr_step hxS h2 hk.1, fun w hw h => ?_⟩
    · rw [upd_ne hxS (mem_union_left _ ha), h1 a ha]
    · by_cases hwx : G.Adj w x
      · exact uni_step hxS hwx fun h4 => hk.2 ⟨w, mem_N.2 ⟨hw, hwx.symm⟩, h4⟩
      · rw [uni_keep hxS hwx]
        exact h3 w hw (by rwa [N_insert_not hwx] at h)

/-! ### Subdivided complete graphs and minimal sets without a coloring -/

/-- `b` and `s` are the branch and subdivision vertices of a subdivided `K_(c+1)` in `S`. -/
def Str (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (b : Fin (c + 1) → V)
    (s : Fin (c + 1) → Fin (c + 1) → V) : Prop :=
  Function.Injective b ∧ (∀ i, b i ∈ S) ∧ (∀ i j, ¬ G.Adj (b i) (b j)) ∧
    ∀ i j, i ≠ j → s i j ∈ S ∧ (N G S (s i j)).card = 2 ∧ G.Adj (s i j) (b i) ∧ G.Adj (s i j) (b j)

/-- `S` contains such a structure. -/
def Bad (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (S : Finset V) : Prop :=
  ∃ (b : Fin (c + 1) → V) (s : Fin (c + 1) → Fin (c + 1) → V), Str G S b s

/-- `f` colors `T` well except possibly at vertices of `W`. -/
def Semi (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → Fin c) (T W : Finset V) : Prop :=
  Pr G f T ∧ ∀ v ∈ T, v ∉ W → (N G T v).Nonempty → Uni G f T v

/-- `S` has a proper conflict-free coloring. -/
def Col (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (S : Finset V) : Prop :=
  ∃ f : V → Fin c, Semi G f S ∅

theorem str_N {S : Finset V} {b : Fin (c + 1) → V} {s : Fin (c + 1) → Fin (c + 1) → V}
    (h : Str G S b s) {i j : Fin (c + 1)} (hij : i ≠ j) : N G S (s i j) = {b i, b j} := by
  obtain ⟨h1, h2, -, h4⟩ := h
  obtain ⟨-, h5, h6, h7⟩ := h4 i j hij
  symm
  refine eq_of_subset_of_card_le ?_ ?_
  · intro u hu
    rcases mem_insert.1 hu with rfl | hu
    · exact mem_N.2 ⟨h2 _, h6⟩
    · rw [mem_singleton.1 hu]; exact mem_N.2 ⟨h2 _, h7⟩
  · rw [h5, card_pair (h1.ne hij)]

theorem str_deg {S : Finset V} {b : Fin (c + 1) → V} {s : Fin (c + 1) → Fin (c + 1) → V}
    (h : Str G S b s) (i : Fin (c + 1)) : c ≤ (N G S (b i)).card := by
  have e : ((univ.erase i).image fun j => s i j).card = c := by
    rw [card_image_of_injOn, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    · rfl
    · intro j hj j' hj' e
      have hj : i ≠ j := (ne_of_mem_erase hj).symm
      have hj' : i ≠ j' := (ne_of_mem_erase hj').symm
      have h1 := str_N h hj
      have e' : s i j = s i j' := e
      rw [e', str_N h hj'] at h1
      have h2 : b j ∈ ({b i, b j'} : Finset V) := by rw [h1]; simp
      rcases mem_insert.1 h2 with h2 | h2
      · exact absurd (h.1 h2) hj.symm
      · exact h.1 (mem_singleton.1 h2)
  rw [← e]
  refine card_le_card fun u hu => ?_
  obtain ⟨j, hj, rfl⟩ := mem_image.1 hu
  obtain ⟨h1, -, h2, -⟩ := h.2.2.2 i j (ne_of_mem_erase hj).symm
  exact mem_N.2 ⟨h1, h2.symm⟩

theorem semi_exists (hc : 5 ≤ c) (k : ℕ) : ∀ T W : Finset V, T.card = k → W ⊆ T →
    (∀ w ∈ W, (N G T w).card = 2) →
    (∀ (b : Fin (c + 1) → V) s, Str G T b s → ∃ i j, i ≠ j ∧ s i j ∈ W) →
    (∀ T' ⊆ T, ¬ Bad G c T' → Col G c T') → ∃ f : V → Fin c, Semi G f T W := by
  induction k with
  | zero =>
    intro T W hT _ _ _ _
    rw [card_eq_zero] at hT
    subst hT
    exact ⟨fun _ => ⟨0, by omega⟩, by simp [Semi, Pr]⟩
  | succ k ih =>
    intro T W hT hWT hW hit hcol
    by_cases hB : Bad G c T
    swap
    · obtain ⟨f, h1, h2⟩ := hcol T Subset.rfl hB
      exact ⟨f, h1, fun v hv _ => h2 v hv (by simp)⟩
    obtain ⟨b, s, hs⟩ := hB
    obtain ⟨i, j, hij, hsW⟩ := hit b s hs
    obtain ⟨x, hx⟩ : ∃ x, x = s i j := ⟨_, rfl⟩
    rw [← hx] at hsW
    have hxT := hWT hsW
    have hNx : N G T x = {b i, b j} := by rw [hx]; exact str_N hs hij
    obtain ⟨T1, hT1⟩ : ∃ T1, T1 = T.erase x := ⟨_, rfl⟩
    have hTi : insert x T1 = T := by rw [hT1]; exact insert_erase hxT
    have hxT1 : x ∉ T1 := by simp [hT1]
    have hsub : T1 ⊆ T := by rw [hT1]; exact erase_subset _ _
    /- neighbors of x have large degree -/
    have big : ∀ v, G.Adj x v → v ∈ T → 4 ≤ (N G T1 v).card := by
      intro v hv hvT
      have h1 : v ∈ N G T x := mem_N.2 ⟨hvT, hv⟩
      have h2 : c ≤ (N G T v).card := by
        rw [hNx] at h1
        rcases mem_insert.1 h1 with rfl | h1
        · exact str_deg hs i
        · rw [mem_singleton.1 h1]; exact str_deg hs j
      rw [← hTi, N_insert_adj hv.symm] at h2
      have := h2.trans (card_insert_le _ _)
      omega
    have same : ∀ v, ¬ G.Adj x v → N G T1 v = N G T v := by
      intro v hv
      rw [← hTi, N_insert_not fun h => hv h.symm]
    obtain ⟨f, h1, h2⟩ := ih T1 (W.erase x) (by rw [hT1, card_erase_of_mem hxT]; omega)
      (by rw [hT1]; exact erase_subset_erase _ hWT) (by
        intro w hw
        have hwW := mem_of_mem_erase hw
        rw [same w fun h => ?_]
        · exact hW w hwW
        · have h3 := big w h (hWT hwW)
          have h4 := card_le_card (N_mono (G := G) hsub w)
          rw [hW w hwW] at h4
          omega) (by
        intro b' s' hs'
        have ht : Str G T b' s' := by
          refine ⟨hs'.1, fun i => hsub (hs'.2.1 i), hs'.2.2.1, fun i j h => ?_⟩
          obtain ⟨h3, h4, h5, h6⟩ := hs'.2.2.2 i j h
          refine ⟨hsub h3, ?_, h5, h6⟩
          rw [← same _ fun h => ?_]
          · exact h4
          · have := big _ h (hsub h3)
            omega
        obtain ⟨i', j', h3, h4⟩ := hit b' s' ht
        refine ⟨i', j', h3, mem_erase.2 ⟨fun e => ?_, h4⟩⟩
        exact hxT1 (e ▸ (hs'.2.2.2 i' j' h3).1))
      fun T' hT' => hcol T' (hT'.trans hsub)
    have hNx1 : N G T1 x = {b i, b j} := by rw [← hNx, ← hTi, N_self]
    have hu : ∀ v ∈ T1, G.Adj x v → Uni G f T1 v := by
      intro v hv h
      have h3 := big v h (hsub hv)
      refine h2 v hv (fun h4 => ?_) (card_pos.1 (by omega))
      have h5 := hW v (mem_of_mem_erase h4)
      have h6 := card_le_card (N_mono (G := G) hsub v)
      omega
    obtain ⟨k, hk⟩ := pick ((N G T1 x).image f ∪ (N G T1 x).biUnion fun w => gd G f T1 w) (by
      refine lt_of_le_of_lt (card_union_le _ _) ?_
      have h3 : (N G T1 x).card ≤ 2 := by rw [hNx1]; exact card_le_two
      have h4 : ∑ w ∈ N G T1 x, (gd G f T1 w).card ≤ ∑ w ∈ N G T1 x, 1 :=
        sum_le_sum fun w hw => (gd_card _ _ _).trans
          (ga_uni (hu w (mem_N.1 hw).1 (mem_N.1 hw).2)).le
      rw [sum_const, smul_eq_mul, mul_one] at h4
      have h5 := card_image_le (s := N G T1 x) (f := f)
      have h6 := card_biUnion_le (s := N G T1 x) (t := fun w => gd G f T1 w)
      omega)
    rw [mem_union, not_or, mem_biUnion] at hk
    refine ⟨Function.update f x k, by rw [← hTi]; exact pr_step hxT1 h1 hk.1, fun v hv hvW hn => ?_⟩
    have hvx : v ≠ x := by rintro rfl; exact hvW hsW
    have hv1 : v ∈ T1 := by rw [hT1]; exact mem_erase.2 ⟨hvx, hv⟩
    rw [← hTi]
    by_cases h : G.Adj v x
    · exact uni_step hxT1 h fun h4 => hk.2 ⟨v, mem_N.2 ⟨hv1, h.symm⟩, h4⟩
    · rw [uni_keep hxT1 h]
      refine h2 v hv1 (fun h4 => hvW (mem_of_mem_erase h4)) ?_
      rwa [same v fun h' => h h'.symm]

/-- `S` is a smallest set that has neither a coloring nor a bad structure. -/
def Mini (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (S : Finset V) : Prop :=
  5 ≤ c ∧ ¬ Bad G c S ∧ ¬ Col G c S ∧ ∀ T ⊂ S, ¬ Bad G c T → Col G c T

/-- After removing a nonempty set `Y` the rest has a coloring that is ready to be extended. -/
theorem mini_semi {S : Finset V} (h : Mini G c S) {T Y : Finset V} (hTY : T ∪ Y = S)
    (hd : Disjoint T Y) (hY : Y.Nonempty) :
    ∃ f : V → Fin c, Pr G f T ∧ (∀ v ∈ T, ga G f T v ≤ 1) ∧
      ∀ v ∈ T, N G Y v = ∅ → (N G S v).Nonempty → Uni G f T v := by
  obtain ⟨hc, hB, -, hmin⟩ := h
  have hN : ∀ v, N G S v = N G T v ∪ N G Y v := fun v => by rw [← hTY]; exact filter_union _ _ _
  have hTS : T ⊆ S := by rw [← hTY]; exact subset_union_left
  have hss : T ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨hTS, fun e => ?_⟩
    obtain ⟨y, hy⟩ := hY
    have : y ∈ T := by rw [e, ← hTY]; exact mem_union_right _ hy
    exact disjoint_left.1 hd this hy
  obtain ⟨f, h1, h2⟩ := semi_exists (G := G) hc _ T
    (T.filter fun v => (N G T v).card = 2 ∧ (N G Y v).Nonempty) rfl (filter_subset _ _)
    (fun w hw => (mem_filter.1 hw).2.1) (by
      intro b s hs
      by_contra hcon
      push_neg at hcon
      refine hB ⟨b, s, hs.1, fun i => hTS (hs.2.1 i), hs.2.2.1, fun i j hij => ?_⟩
      obtain ⟨h3, h4, h5, h6⟩ := hs.2.2.2 i j hij
      refine ⟨hTS h3, ?_, h5, h6⟩
      have h7 := hcon i j hij
      rw [mem_filter] at h7
      have h8 : N G Y (s i j) = ∅ := by
        rw [← not_nonempty_iff_eq_empty]; exact fun h => h7 ⟨h3, h4, h⟩
      rw [hN, h8, union_empty, h4])
    fun T' hT' => hmin T' (lt_of_le_of_lt hT' hss)
  refine ⟨f, h1, fun v hv => ?_, fun v hv h3 h4 => h2 v hv ?_ ?_⟩
  · by_cases hu : Uni G f T v
    · exact (ga_uni hu).le
    · refine ga_small ?_
      by_cases hn : (N G T v).Nonempty
      · have h3 : v ∈ T.filter fun v => (N G T v).card = 2 ∧ (N G Y v).Nonempty := by
          by_contra h3; exact hu (h2 v hv h3 hn)
        have := (mem_filter.1 h3).2.1
        omega
      · rw [not_nonempty_iff_eq_empty.1 hn]; simp
  · rw [mem_filter, h3]; simp
  · rwa [hN, h3, union_empty] at h4

/-! ### Reducible configurations -/

theorem mini_done {S : Finset V} (h : Mini G c S) (f : V → Fin c) (h1 : Pr G f S)
    (h2 : ∀ v ∈ S, (N G S v).Nonempty → Uni G f S v) : False :=
  h.2.2.1 ⟨f, h1, fun v hv _ => h2 v hv⟩

theorem uni_one {f : V → Fin c} {S : Finset V} {v u : V} (h : N G S v = {u}) : Uni G f S v :=
  ⟨u, by simp [h], fun w hw _ => by rw [h] at hw; exact mem_singleton.1 hw⟩

theorem ga_keep {f : V → Fin c} {S : Finset V} {v x : V} {k : Fin c} (hx : x ∉ S)
    (h : ¬ G.Adj v x) : ga G (Function.update f x k) (insert x S) v = ga G f S v := by
  have e : (N G (insert x S) v).image (Function.update f x k) = (N G S v).image f := by
    rw [N_insert_not h]
    exact image_congr fun u hu => upd_ne hx (mem_N.1 hu).1
  unfold ga
  rw [e]
  by_cases hu : Uni G f S v
  · rw [if_pos hu, if_pos ((uni_keep hx h).2 hu)]
  · rw [if_neg hu, if_neg fun h1 => hu ((uni_keep hx h).1 h1)]

/-- One coloring step: `x` gets a color outside `E`. -/
theorem one_step {T : Finset V} {f : V → Fin c} (hf : Pr G f T) (hg : ∀ w ∈ T, ga G f T w ≤ 1)
    {x : V} (hx : x ∉ T) (E : Finset (Fin c))
    (hE : ((N G T x).image f).card + (N G T x).card + E.card < c) :
    ∃ f1 : V → Fin c, (∀ w ∈ T, f1 w = f w) ∧ Pr G f1 (insert x T) ∧ f1 x ∉ E ∧
      (∀ w ∈ T, ga G f1 (insert x T) w ≤ 1) ∧
      (∀ w ∈ T, G.Adj w x → Uni G f1 (insert x T) w) ∧
      ∀ w ∈ T, ¬ G.Adj w x → (Uni G f1 (insert x T) w ↔ Uni G f T w) := by
  obtain ⟨k, hk⟩ := pick ((N G T x).image f ∪ ((N G T x).biUnion fun w => gd G f T w) ∪ E) (by
    refine lt_of_le_of_lt (card_union_le _ _) ?_
    have h1 := card_union_le ((N G T x).image f) ((N G T x).biUnion fun w => gd G f T w)
    have h4 : ∑ w ∈ N G T x, (gd G f T w).card ≤ ∑ w ∈ N G T x, 1 :=
      sum_le_sum fun w hw => (gd_card _ _ _).trans (hg w (mem_N.1 hw).1)
    rw [sum_const, smul_eq_mul, mul_one] at h4
    have h6 := card_biUnion_le (s := N G T x) (t := fun w => gd G f T w)
    omega)
  rw [mem_union, mem_union, not_or, not_or, mem_biUnion] at hk
  have hu : ∀ w ∈ T, G.Adj w x → Uni G (Function.update f x k) (insert x T) w := fun w hw h =>
    uni_step hx h fun h4 => hk.1.2 ⟨w, mem_N.2 ⟨hw, h.symm⟩, h4⟩
  refine ⟨Function.update f x k, fun w hw => upd_ne hx hw, pr_step hx hf hk.1.1, ?_,
    fun w hw => ?_, hu, fun w hw h => uni_keep hx h⟩
  · rw [Function.update_self]; exact hk.2
  · by_cases h : G.Adj w x
    · exact (ga_uni (hu w hw h)).le
    · rw [ga_keep hx h]; exact hg w hw

/-- One color for every vertex of `L`, taken from its neighbors in `T`. -/
theorem colors_of (f : V → Fin c) (T L : Finset V) : ∃ E : Finset (Fin c), E.card ≤ L.card ∧
    ∀ l ∈ L, (N G T l).Nonempty → ∃ p ∈ N G T l, f p ∈ E := by
  classical
  refine ⟨((L.filter fun l => (N G T l).Nonempty).attach).image fun l =>
    f (mem_filter.1 l.2).2.choose, ?_, fun l hl h => ?_⟩
  · refine card_image_le.trans ?_
    rw [card_attach]; exact card_filter_le _ _
  · have hm : l ∈ L.filter fun l => (N G T l).Nonempty := mem_filter.2 ⟨hl, h⟩
    exact ⟨_, (mem_filter.1 hm).2.choose_spec, mem_image.2 ⟨⟨l, hm⟩, mem_attach _ _, rfl⟩⟩

/-- Every degree is at least two. -/
theorem mini_deg {S : Finset V} (h : Mini G c S) {x : V} (hx : x ∈ S) : 2 ≤ (N G S x).card := by
  by_contra hd
  have hi : insert x (S.erase x) = S := insert_erase hx
  have hxT : x ∉ S.erase x := by simp
  have hN : N G (S.erase x) x = N G S x := by conv_rhs => rw [← hi, N_self]
  obtain ⟨f, h1, h2, h3⟩ := mini_semi h (T := S.erase x) (Y := {x})
    (by rw [union_comm, ← insert_eq, hi]) (by simp) (singleton_nonempty x)
  have hc := h.1
  obtain ⟨f1, -, h5, -, -, h6, h7⟩ := one_step h1 h2 hxT ∅ (by
    have := card_image_le (s := N G (S.erase x) x) (f := f)
    rw [hN] at *
    simp only [card_empty]
    omega)
  rw [hi] at h5 h6 h7
  refine mini_done h f1 h5 fun v hv hn => ?_
  by_cases hvx : v = x
  · subst hvx
    have := card_pos.2 hn
    obtain ⟨u, hu⟩ := card_eq_one.1 (show (N G S v).card = 1 by omega)
    exact uni_one hu
  · have hvT := mem_erase.2 ⟨hvx, hv⟩
    by_cases h8 : G.Adj v x
    · exact h6 v hvT h8
    · rw [h7 v hvT h8]
      refine h3 v hvT ?_ hn
      ext u
      simp only [mem_N, mem_singleton, notMem_empty, iff_false]
      rintro ⟨rfl, h9⟩; exact h8 h9

/-- Neighbors of `v` of degree at most `k`. -/
def Lo (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (k : ℕ) (v : V) : Finset V :=
  (N G S v).filter fun u => (N G S u).card ≤ k

theorem mem_Lo {S : Finset V} {k : ℕ} {v u : V} :
    u ∈ Lo G S k v ↔ (u ∈ S ∧ G.Adj v u) ∧ (N G S u).card ≤ k := by
  rw [Lo, mem_filter, mem_N]

/-- Lemmas 2.1 and 2.2. -/
theorem mini_low {S : Finset V} (h : Mini G c S) {k : ℕ} (hk : k = 2 ∨ k = 3 ∧ 7 ≤ c) {v : V}
    (hv : v ∈ S) (hne : (Lo G S k v).Nonempty) : c + (Lo G S k v).card ≤ 2 * (N G S v).card := by
  by_contra hcon
  push_neg at hcon
  have hc := h.1
  obtain ⟨L, hL⟩ : ∃ L, L = Lo G S k v := ⟨_, rfl⟩
  rw [← hL] at hcon hne
  have hvL : v ∉ L := by rw [hL, mem_Lo]; exact fun h => G.loopless.irrefl _ h.1.2
  have hLS : ∀ l ∈ L, l ∈ S := fun l hl => by rw [hL, mem_Lo] at hl; exact hl.1.1
  have hLv : ∀ l ∈ L, G.Adj v l := fun l hl => by rw [hL, mem_Lo] at hl; exact hl.1.2
  have hLk : ∀ l ∈ L, (N G S l).card ≤ k := fun l hl => by rw [hL, mem_Lo] at hl; exact hl.2
  obtain ⟨T, hT⟩ : ∃ T, T = S \ insert v L := ⟨_, rfl⟩
  have hTm : ∀ w, w ∈ T ↔ w ∈ S ∧ w ≠ v ∧ w ∉ L := fun w => by
    rw [hT, mem_sdiff, mem_insert, not_or]
  have hvT : v ∉ T := fun h => ((hTm v).1 h).2.1 rfl
  have hYS : insert v L ⊆ S := insert_subset hv hLS
  have hTY : T ∪ insert v L = S := by rw [hT]; exact sdiff_union_of_subset hYS
  have hdd : Disjoint T (insert v L) := by rw [hT]; exact sdiff_disjoint
  have hAL : insert v T ∪ L = S := by
    rw [← hTY]; ext w; simp only [mem_union, mem_insert]; tauto
  have hdis : Disjoint (insert v T) L := by
    rw [disjoint_insert_left]
    exact ⟨hvL, (disjoint_insert_right.1 hdd).2⟩
  have hNv : N G S v = N G T v ∪ L := by
    ext w
    rw [mem_union, mem_N, mem_N, hTm]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : w ∈ L
      · exact Or.inr h3
      · exact Or.inl ⟨⟨h1, h2.ne', h3⟩, h2⟩
    · rintro (⟨h1, h2⟩ | h1)
      · exact ⟨h1.1, h2⟩
      · exact ⟨hLS w h1, hLv w h1⟩
  have hNvc : (N G S v).card = (N G T v).card + L.card := by
    rw [hNv, card_union_of_disjoint]
    exact disjoint_left.2 fun w hw hw' => ((hTm w).1 (mem_N.1 hw).1).2.2 hw'
  have hLp := card_pos.2 hne
  obtain ⟨f, h1, h2, h3⟩ := mini_semi h hTY hdd (insert_nonempty _ _)
  obtain ⟨E, hE1, hE2⟩ := colors_of (G := G) f T L
  obtain ⟨f1, h4, h5, h6, h7, h8, h9⟩ := one_step h1 h2 hvT E (by
    have := card_image_le (s := N G T v) (f := f)
    omega)
  have hNA : N G (insert v T) v = N G T v := N_self _ _
  have gv : ga G f1 (insert v T) v ≤ max 1 ((N G T v).card / 2) := by
    rw [← hNA]; exact ga_le_half _ _ _
  obtain ⟨f2, k1, k2, k3⟩ := fill h5 L hdis (by
    intro l hl
    rw [hAL, N_insert_adj (hLv l hl).symm, sum_insert fun h => hvT (mem_N.1 h).1]
    have e1 : ∑ w ∈ N G T l, ga G f1 (insert v T) w ≤ ∑ w ∈ N G T l, 1 :=
      sum_le_sum fun w hw => h7 w (mem_N.1 hw).1
    rw [sum_const, smul_eq_mul, mul_one] at e1
    have e2 : (N G T l).card + 1 ≤ k := by
      refine le_trans ?_ (hLk l hl)
      rw [← card_insert_of_notMem (s := N G T l) (a := v) fun h => hvT (mem_N.1 h).1]
      refine card_le_card fun w hw => ?_
      rcases mem_insert.1 hw with rfl | hw
      · exact mem_N.2 ⟨hv, (hLv l hl).symm⟩
      · exact mem_N.2 ⟨((hTm w).1 (mem_N.1 hw).1).1, (mem_N.1 hw).2⟩
    have e3 := hLk l hl
    rcases hk with rfl | ⟨rfl, h7c⟩ <;> omega)
  rw [hAL] at k2 k3
  refine mini_done h f2 k2 fun w hw hn => ?_
  by_cases hwv : w = v
  · subst hwv
    refine k3 w (mem_insert_self _ _) (Or.inr ?_)
    obtain ⟨l, hl⟩ := hne
    exact ⟨l, mem_N.2 ⟨hl, hLv l hl⟩⟩
  by_cases hwL : w ∈ L
  · have hvw : v ∈ N G S w := mem_N.2 ⟨hv, (hLv w hwL).symm⟩
    by_cases hall : ∃ p ∈ N G S w, f2 p ≠ f2 v
    · obtain ⟨p, hp, hpv⟩ := hall
      refine uni_of_two ?_ hp hvw hpv
      have := hLk w hwL
      rcases hk with rfl | ⟨rfl, -⟩ <;> omega
    · push_neg at hall
      refine uni_one (u := v) (eq_singleton_iff_unique_mem.2 ⟨hvw, fun p hp => ?_⟩)
      by_contra hpv
      have hpS := (mem_N.1 hp).1
      by_cases hpL : p ∈ L
      · exact k2 p hpS v hv (hLv p hpL).symm (hall p hp)
      · obtain ⟨q, hq, hqE⟩ := hE2 w hwL ⟨p, mem_N.2 ⟨(hTm p).2 ⟨hpS, hpv, hpL⟩, (mem_N.1 hp).2⟩⟩
        have hqT := (mem_N.1 hq).1
        have h10 := hall q (mem_N.2 ⟨((hTm q).1 hqT).1, (mem_N.1 hq).2⟩)
        rw [k1 q (mem_insert_of_mem hqT), k1 v (mem_insert_self _ _), h4 q hqT] at h10
        exact h6 (h10 ▸ hqE)
  · have hwT : w ∈ T := (hTm w).2 ⟨hw, hwv, hwL⟩
    refine k3 w (mem_insert_of_mem hwT) ?_
    by_cases hav : G.Adj w v
    · exact Or.inl (h8 w hwT hav)
    by_cases hal : (N G L w).Nonempty
    · exact Or.inr hal
    refine Or.inl ((h9 w hwT hav).2 (h3 w hwT ?_ hn))
    rw [N_insert_not hav, not_nonempty_iff_eq_empty.1 hal]

/-- Vertices of degree two are not adjacent. -/
theorem mini_indep {S : Finset V} (h : Mini G c S) {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : G.Adj x y) (h1 : (N G S x).card = 2) (h2 : (N G S y).card = 2) : False := by
  have hm : y ∈ Lo G S 2 x := mem_Lo.2 ⟨⟨hy, hxy⟩, h2.le⟩
  have h3 := mini_low h (Or.inl rfl) hx ⟨y, hm⟩
  have h4 := card_pos.2 ⟨y, hm⟩
  have h5 := h.1
  omega

/-! ### Two adjacent vertices -/

/-- The part of `S` that stays colored when `x`, `y` and their neighbors of degree two are removed. -/
def Rest (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x y : V) : Finset V :=
  S \ (insert x (insert y (Lo G S 2 x ∪ Lo G S 2 y)))

theorem mem_Rest {S : Finset V} {x y w : V} :
    w ∈ Rest G S x y ↔ w ∈ S ∧ w ≠ x ∧ w ≠ y ∧ w ∉ Lo G S 2 x ∧ w ∉ Lo G S 2 y := by
  simp only [Rest, mem_sdiff, mem_insert, mem_union, not_or]

theorem Rest_symm (S : Finset V) (x y : V) : Rest G S x y = Rest G S y x := by
  ext w; simp only [mem_Rest]; tauto

theorem two_step {T : Finset V} {f : V → Fin c} (hf : Pr G f T) (hg : ∀ w ∈ T, ga G f T w ≤ 1)
    {x y : V} (hx : x ∉ T) (hy : y ∉ T) (hxy : x ≠ y) (Ex Ey : Finset (Fin c))
    (h1 : ((N G T x).image f).card + (N G T x).card + Ex.card < c)
    (h2 : ((N G T y).image f).card + (N G T y).card + Ey.card + 1 < c) :
    ∃ f1 : V → Fin c, (∀ w ∈ T, f1 w = f w) ∧ Pr G f1 (insert y (insert x T)) ∧ f1 x ∉ Ex ∧
      f1 y ∉ Ey ∧ (∀ w ∈ T, G.Adj w x ∨ G.Adj w y → Uni G f1 (insert y (insert x T)) w) ∧
      (∀ w ∈ T, ¬ G.Adj w x → ¬ G.Adj w y →
        (Uni G f1 (insert y (insert x T)) w ↔ Uni G f T w)) ∧
      ∀ w ∈ T, ga G f1 (insert y (insert x T)) w ≤ 1 := by
  obtain ⟨f1, a1, a2, a3, a4, a5, a6⟩ := one_step hf hg hx Ex h1
  have hy' : y ∉ insert x T := by rw [mem_insert, not_or]; exact ⟨hxy.symm, hy⟩
  /- the second step does not protect `x` -/
  obtain ⟨k, hk⟩ := pick (insert (f1 x) ((N G T y).image f) ∪
      ((N G T y).biUnion fun w => gd G f1 (insert x T) w) ∪ Ey) (by
    refine lt_of_le_of_lt (card_union_le _ _) ?_
    have h3 := card_union_le (insert (f1 x) ((N G T y).image f))
      ((N G T y).biUnion fun w => gd G f1 (insert x T) w)
    have h4 : ∑ w ∈ N G T y, (gd G f1 (insert x T) w).card ≤ ∑ w ∈ N G T y, 1 :=
      sum_le_sum fun w hw => (gd_card _ _ _).trans (a4 w (mem_N.1 hw).1)
    rw [sum_const, smul_eq_mul, mul_one] at h4
    have h5 := card_biUnion_le (s := N G T y) (t := fun w => gd G f1 (insert x T) w)
    have h6 := card_insert_le (f1 x) ((N G T y).image f)
    omega)
  simp only [mem_union, not_or, mem_biUnion, mem_insert] at hk
  obtain ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩ := hk
  refine ⟨Function.update f1 y k, fun w hw => ?_, pr_step hy' a2 ?_, ?_, ?_, fun w hw h => ?_,
    fun w hw h h' => ?_, fun w hw => ?_⟩
  · rw [upd_ne hy' (mem_insert_of_mem hw), a1 w hw]
  · intro hc
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hc
    obtain ⟨hu1, hu2⟩ := mem_N.1 hu
    rcases mem_insert.1 hu1 with rfl | hu1
    · exact b1 rfl
    · exact b2 (mem_image.2 ⟨u, mem_N.2 ⟨hu1, hu2⟩, (a1 u hu1).symm⟩)
  · rw [upd_ne hy' (mem_insert_self _ _)]; exact a3
  · rw [Function.update_self]; exact b4
  · by_cases hwy : G.Adj w y
    · exact uni_step hy' hwy fun h4 => b3 ⟨w, mem_N.2 ⟨hw, hwy.symm⟩, h4⟩
    · rw [uni_keep hy' hwy]
      exact a5 w hw (h.resolve_right hwy)
  · rw [uni_keep hy' h', a6 w hw h]
  · by_cases hwy : G.Adj w y
    · exact (ga_uni (uni_step hy' hwy fun h4 => b3 ⟨w, mem_N.2 ⟨hw, hwy.symm⟩, h4⟩)).le
    · rw [ga_keep hy' hwy]; exact a4 w hw

/-- Finishing the coloring after `x` and `y` are colored. -/
theorem pair_finish {S : Finset V} (h : Mini G c S) {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : G.Adj x y) (dx : 2 < (N G S x).card) (dy : 2 < (N G S y).card) {f f1 : V → Fin c}
    {T : Finset V} (hT : T = Rest G S x y)
    (h3 : ∀ v ∈ T, N G (S \ T) v = ∅ → (N G S v).Nonempty →
      Uni G f T v)
    (hg : ∀ w ∈ T, ga G f1 (insert y (insert x T)) w ≤ 1)
    (a1 : Pr G f1 (insert y (insert x T)))
    (a2 : ∀ w ∈ T, G.Adj w x ∨ G.Adj w y →
      Uni G f1 (insert y (insert x T)) w)
    (a3 : ∀ w ∈ T, ¬ G.Adj w x → ¬ G.Adj w y →
        (Uni G f1 (insert y (insert x T)) w ↔ Uni G f T w))
    (cx : (N G T x).card ≤ 2) (cy : (N G T y).card ≤ 2)
    (ex : ∀ l ∈ Lo G S 2 x, ∀ p ∈ N G T l, f1 p ≠ f1 x)
    (ey : ∀ l ∈ Lo G S 2 y, ∀ p ∈ N G T l, f1 p ≠ f1 y)
    (ux : (Lo G S 2 x).Nonempty ∨ Uni G f1 (insert y (insert x T)) x)
    (uy : (Lo G S 2 y).Nonempty ∨ Uni G f1 (insert y (insert x T)) y) : False := by
  have hTm : ∀ w, w ∈ T ↔ w ∈ S ∧ w ≠ x ∧ w ≠ y ∧ w ∉ Lo G S 2 x ∧ w ∉ Lo G S 2 y :=
    fun w => by rw [hT, mem_Rest]
  obtain ⟨L, hL⟩ : ∃ L, L = Lo G S 2 x ∪ Lo G S 2 y := ⟨_, rfl⟩
  have hLm : ∀ l, l ∈ L ↔ l ∈ Lo G S 2 x ∨ l ∈ Lo G S 2 y := fun l => by rw [hL, mem_union]
  have hLS : ∀ l ∈ L, l ∈ S ∧ (N G S l).card = 2 := by
    intro l hl
    have hh : l ∈ S ∧ (N G S l).card ≤ 2 := by
      rcases (hLm l).1 hl with h1 | h1 <;> exact ⟨(mem_Lo.1 h1).1.1, (mem_Lo.1 h1).2⟩
    exact ⟨hh.1, le_antisymm hh.2 (mini_deg h hh.1)⟩
  have hxL : x ∉ L := fun h1 => by have := (hLS x h1).2; omega
  have hyL : y ∉ L := fun h1 => by have := (hLS y h1).2; omega
  have hAL : insert y (insert x T) ∪ L = S := by
    ext w
    simp only [mem_union, mem_insert, hTm, hLm]
    constructor
    · rintro ((rfl | rfl | h1) | h1)
      · exact hy
      · exact hx
      · exact h1.1
      · exact (hLS w ((hLm w).2 h1)).1
    · intro h1; tauto
  have hdis : Disjoint (insert y (insert x T)) L := by
    rw [disjoint_insert_left, disjoint_insert_left]
    refine ⟨hyL, hxL, disjoint_left.2 fun w hw hw' => ?_⟩
    have h1 := (hTm w).1 hw
    rcases (hLm w).1 hw' with h2 | h2
    · exact (h1.2.2).2.1 h2
    · exact (h1.2.2).2.2 h2
  have hc := h.1
  have hAS : insert y (insert x T) ⊆ S := by rw [← hAL]; exact subset_union_left
  have hg' : ∀ w ∈ insert y (insert x T), ga G f1 (insert y (insert x T)) w ≤ 1 := by
    intro w hw
    rcases mem_insert.1 hw with rfl | hw
    · refine ga_small ?_
      rw [N_self, N_insert_adj hxy.symm]
      exact (card_insert_le _ _).trans (by omega)
    · rcases mem_insert.1 hw with rfl | hw
      · refine ga_small ?_
        rw [N_insert_adj hxy, N_self]
        exact (card_insert_le _ _).trans (by omega)
      · exact hg w hw
  obtain ⟨f2, k1, k2, k3⟩ := fill a1 L hdis (by
    intro l hl
    rw [hAL, (hLS l hl).2]
    have e1 : ∑ w ∈ N G (insert y (insert x T)) l, ga G f1 (insert y (insert x T)) w ≤
        ∑ w ∈ N G (insert y (insert x T)) l, 1 := sum_le_sum fun w hw => hg' w (mem_N.1 hw).1
    rw [sum_const, smul_eq_mul, mul_one] at e1
    have e2 := card_le_card (N_mono (G := G) hAS l)
    rw [(hLS l hl).2] at e2
    omega)
  rw [hAL] at k2 k3
  have low : ∀ r t, r ∈ insert y (insert x T) → t ∈ insert y (insert x T) → r ≠ t → G.Adj r t →
      (∀ p ∈ S, p ∉ L → p ≠ r → p ≠ t → p ∈ T) →
      (∀ l ∈ Lo G S 2 r, ∀ p ∈ N G T l, f1 p ≠ f1 r) → ∀ w ∈ Lo G S 2 r, w ∈ L →
      Uni G f2 S w := by
    intro r t hr ht hrt hadj hsT hq w hw hwL
    have h1 := (mem_Lo.1 hw).1
    have h2 := (hLS w hwL).2
    have hrw : r ∈ N G S w := mem_N.2 ⟨hAS hr, h1.2.symm⟩
    obtain ⟨p, hp, hpr⟩ := exists_mem_ne (by omega : 1 < (N G S w).card) r
    have hp1 := mem_N.1 hp
    refine uni_of_two (by omega) hp hrw ?_
    have hpL : p ∉ L := fun h4 => mini_indep h h1.1 hp1.1 hp1.2 h2 (hLS p h4).2
    by_cases hpt : p = t
    · subst hpt; exact k2 p hp1.1 r (hAS hr) hadj.symm
    · have hpT := hsT p hp1.1 hpL hpr hpt
      rw [k1 p (mem_insert_of_mem (mem_insert_of_mem hpT)), k1 r hr]
      exact hq w hw p (mem_N.2 ⟨hpT, hp1.2⟩)
  have hTL : ∀ p ∈ S, p ∉ L → p ≠ x → p ≠ y → p ∈ T := fun p h1 h2 h4 h5 => by
    rw [hLm, not_or] at h2
    exact (hTm p).2 ⟨h1, h4, h5, h2⟩
  have mx : x ∈ insert y (insert x T) := by simp
  have my : y ∈ insert y (insert x T) := by simp
  refine mini_done h f2 k2 fun w hw hn => ?_
  by_cases hwx : w = x
  · subst hwx
    refine k3 w mx ?_
    rcases ux with ⟨l, hl⟩ | hu
    · exact Or.inr ⟨l, mem_N.2 ⟨(hLm l).2 (Or.inl hl), (mem_Lo.1 hl).1.2⟩⟩
    · exact Or.inl hu
  by_cases hwy : w = y
  · subst hwy
    refine k3 w my ?_
    rcases uy with ⟨l, hl⟩ | hu
    · exact Or.inr ⟨l, mem_N.2 ⟨(hLm l).2 (Or.inr hl), (mem_Lo.1 hl).1.2⟩⟩
    · exact Or.inl hu
  by_cases hwL : w ∈ L
  · rcases (hLm w).1 hwL with h1 | h1
    · exact low x y mx my hxy.ne hxy hTL ex w h1 hwL
    · exact low y x my mx hxy.ne' hxy.symm (fun p h1 h2 h4 h5 => hTL p h1 h2 h5 h4) ey w h1 hwL
  have hwT := hTL w hw hwL hwx hwy
  refine k3 w (mem_insert_of_mem (mem_insert_of_mem hwT)) ?_
  by_cases hav : G.Adj w x ∨ G.Adj w y
  · exact Or.inl (a2 w hwT hav)
  by_cases hal : (N G L w).Nonempty
  · exact Or.inr hal
  rw [not_or] at hav
  refine Or.inl ((a3 w hwT hav.1 hav.2).2 (h3 w hwT ?_ hn))
  ext u
  simp only [mem_N, mem_sdiff, notMem_empty, iff_false]
  rintro ⟨⟨h1, h2⟩, h4⟩
  by_cases h5 : u ∈ L
  · exact hal ⟨u, mem_N.2 ⟨h5, h4⟩⟩
  · exact h2 (hTL u h1 h5 (by rintro rfl; exact hav.1 h4) (by rintro rfl; exact hav.2 h4))

theorem split_card {S : Finset V} (h : Mini G c S) {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : G.Adj x y) (dx : 2 < (N G S x).card) (dy : 2 < (N G S y).card) :
    (N G S x).card = (N G (Rest G S x y) x).card + (Lo G S 2 x).card + 1 := by
  have e : N G S x = insert y (N G (Rest G S x y) x ∪ Lo G S 2 x) := by
    ext w
    simp only [mem_insert, mem_union, mem_N, mem_Rest]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : w = y
      · exact Or.inl h3
      by_cases h4 : (N G S w).card ≤ 2
      · exact Or.inr (Or.inr (mem_Lo.2 ⟨⟨h1, h2⟩, h4⟩))
      · exact Or.inr (Or.inl ⟨⟨h1, h2.ne', h3, fun h5 => h4 (mem_Lo.1 h5).2,
          fun h5 => h4 (mem_Lo.1 h5).2⟩, h2⟩)
    · rintro (rfl | ⟨h1, h2⟩ | h1)
      · exact ⟨hy, hxy⟩
      · exact ⟨h1.1, h2⟩
      · exact (mem_Lo.1 h1).1
  rw [e, card_insert_of_notMem, card_union_of_disjoint]
  · exact disjoint_left.2 fun w hw hw' => ((mem_Rest.1 (mem_N.1 hw).1).2.2).2.1 hw'
  · rw [mem_union, not_or]
    refine ⟨fun hw => (mem_Rest.1 (mem_N.1 hw).1).2.2.1 rfl, fun hw => ?_⟩
    have := (mem_Lo.1 hw).2
    omega

/-- The coloring of the rest before `x` and `y` are colored. -/
theorem rest_semi {S : Finset V} (h : Mini G c S) {x y : V} (hx : x ∈ S) {T : Finset V}
    (hT : T = Rest G S x y) : ∃ f : V → Fin c, Pr G f T ∧ (∀ v ∈ T, ga G f T v ≤ 1) ∧
      ∀ v ∈ T, N G (S \ T) v = ∅ → (N G S v).Nonempty → Uni G f T v := by
  have hs : T ⊆ S := by rw [hT]; exact sdiff_subset
  refine mini_semi h (union_sdiff_of_subset hs) disjoint_sdiff ⟨x, mem_sdiff.2 ⟨hx, fun h1 => ?_⟩⟩
  rw [hT, mem_Rest] at h1
  exact h1.2.1 rfl

theorem not_mem_rest {S : Finset V} (x y : V) : x ∉ Rest G S x y ∧ y ∉ Rest G S x y :=
  ⟨fun h => (mem_Rest.1 h).2.1 rfl, fun h => (mem_Rest.1 h).2.2.1 rfl⟩

/-- Colors chosen for the low neighbors of `x` keep them conflict-free. -/
theorem low_ok {S T : Finset V} (h : Mini G c S) {x y : V} (hx : x ∈ S) (hxT : x ∉ T)
    (hTS : T ⊆ S) {f f1 : V → Fin c} (hff : ∀ w ∈ T, f1 w = f w) {E : Finset (Fin c)}
    (hE : ∀ l ∈ Lo G S 2 x, (N G T l).Nonempty → ∃ p ∈ N G T l, f p ∈ E) (hfx : f1 x ∉ E) :
    ∀ l ∈ Lo G S 2 x, ∀ p ∈ N G T l, f1 p ≠ f1 x := by
  intro l hl p hp e
  obtain ⟨q, hq, hqE⟩ := hE l hl ⟨p, hp⟩
  have h1 := mem_Lo.1 hl
  have hx1 : x ∈ N G S l := mem_N.2 ⟨hx, h1.1.2.symm⟩
  have h2 : insert x (N G T l) ⊆ N G S l := insert_subset hx1 (N_mono hTS l)
  have h3 := card_le_card h2
  rw [card_insert_of_notMem fun h => hxT (mem_N.1 h).1] at h3
  have h4 : (N G T l).card ≤ 1 := by have := h1.2; omega
  have h5 := card_le_one.1 h4 p hp q hq
  subst h5
  rw [← e, hff p (mem_N.1 hp).1] at hfx
  exact hfx hqE

/-- Claim 6, both vertices have a neighbor of degree two. -/
theorem pair_low {S : Finset V} (h : Mini G c S) {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : G.Adj x y) (dx : 2 < (N G S x).card) (dy : 2 < (N G S y).card) (hc : c ≤ 6)
    (lx : (Lo G S 2 x).Nonempty) (ly : (Lo G S 2 y).Nonempty)
    (cx : 2 * (N G S x).card ≤ (Lo G S 2 x).card + c + 1)
    (cy : 2 * (N G S y).card ≤ (Lo G S 2 y).card + c) : False := by
  obtain ⟨T, hT⟩ : ∃ T, T = Rest G S x y := ⟨_, rfl⟩
  have sx := split_card h hx hy hxy dx dy
  have sy := split_card h hy hx hxy.symm dy dx
  rw [Rest_symm S y x, ← hT] at sy
  rw [← hT] at sx
  have hnx : x ∉ T := by rw [hT]; exact (not_mem_rest x y).1
  have hny : y ∉ T := by rw [hT]; exact (not_mem_rest x y).2
  have hTS : T ⊆ S := by rw [hT]; exact sdiff_subset
  obtain ⟨f, h1, h2, h3⟩ := rest_semi h hx hT
  obtain ⟨Ex, ex1, ex2⟩ := colors_of (G := G) f T (Lo G S 2 x)
  obtain ⟨Ey, ey1, ey2⟩ := colors_of (G := G) f T (Lo G S 2 y)
  have px := card_pos.2 lx
  have py := card_pos.2 ly
  have ix := card_image_le (s := N G T x) (f := f)
  have iy := card_image_le (s := N G T y) (f := f)
  obtain ⟨f1, a0, a1, a2, a3, a4, a5, a6⟩ := two_step h1 h2 hnx hny hxy.ne Ex Ey
    (by omega) (by omega)
  exact pair_finish h hx hy hxy dx dy hT h3 a6 a1 a4 a5 (by omega) (by omega)
    (low_ok (y := y) h hx hnx hTS a0 ex2 a2) (low_ok (y := y) h hy hny hTS a0 ey2 a3) (Or.inl lx)
    (Or.inl ly)

/-- Either two neighbors have different colors or all colors agree. -/
theorem two_or_one (f : V → Fin c) (Q : Finset V) :
    (∃ p ∈ Q, ∃ q ∈ Q, f p ≠ f q) ∨ (Q.image f).card ≤ 1 := by
  by_cases h : ∃ p ∈ Q, ∃ q ∈ Q, f p ≠ f q
  · exact Or.inl h
  · push_neg at h
    refine Or.inr (card_le_one.2 fun a ha b hb => ?_)
    obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hb
    exact h p hp q hq

/-- A vertex with three neighbors `N T x` and `y`, all of large degree, gets a unique color. -/
theorem three_uni {T A : Finset V} {f f1 : V → Fin c} {x y : V} (hTA : T ⊆ A)
    (hff : ∀ w ∈ T, f1 w = f w) (hy : y ∈ A) (hxy : G.Adj x y) (h3 : (N G A x).card ≤ 3)
    (hne : (N G T x).Nonempty)
    (h : (∃ p ∈ N G T x, ∃ q ∈ N G T x, f p ≠ f q) ∨ f1 y ∉ (N G T x).image f) :
    Uni G f1 A x := by
  rcases h with ⟨p, hp, q, hq, e⟩ | h
  · refine uni_of_two h3 (N_mono hTA x hp) (N_mono hTA x hq) ?_
    rwa [hff p (mem_N.1 hp).1, hff q (mem_N.1 hq).1]
  · obtain ⟨p, hp⟩ := hne
    refine uni_of_two h3 (N_mono hTA x hp) (mem_N.2 ⟨hy, hxy⟩) fun e => h ?_
    rw [← e, hff p (mem_N.1 hp).1]
    exact mem_image_of_mem _ hp

theorem card_ins {T : Finset V} {x y : V} (hxy : G.Adj x y) :
    (N G (insert y (insert x T)) x).card ≤ (N G T x).card + 1 := by
  rw [N_insert_adj hxy, N_self]; exact card_insert_le _ _

theorem card_ins' {T : Finset V} {x y : V} (hxy : G.Adj x y) :
    (N G (insert y (insert x T)) y).card ≤ (N G T y).card + 1 := by
  rw [N_self, N_insert_adj hxy.symm]; exact card_insert_le _ _

/-- Claim 6, `x` has degree three and no neighbor of degree two. -/
theorem pair_three {S : Finset V} (h : Mini G c S) {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : G.Adj x y) (dx : (N G S x).card = 3) (dy : 2 < (N G S y).card) (hc : c ≤ 6)
    (lx : Lo G S 2 x = ∅) (ly : (Lo G S 2 y).Nonempty)
    (cy : 2 * (N G S y).card ≤ (Lo G S 2 y).card + c) : False := by
  obtain ⟨T, hT⟩ : ∃ T, T = Rest G S x y := ⟨_, rfl⟩
  have sx := split_card h hx hy hxy (by omega) dy
  have sy := split_card h hy hx hxy.symm dy (by omega)
  rw [Rest_symm S y x, ← hT] at sy
  rw [← hT, lx, card_empty] at sx
  have hnx : x ∉ T := by rw [hT]; exact (not_mem_rest x y).1
  have hny : y ∉ T := by rw [hT]; exact (not_mem_rest x y).2
  have hTS : T ⊆ S := by rw [hT]; exact sdiff_subset
  obtain ⟨f, h1, h2, h3⟩ := rest_semi h hx hT
  obtain ⟨Ey, ey1, ey2⟩ := colors_of (G := G) f T (Lo G S 2 y)
  have py := card_pos.2 ly
  have ix := card_image_le (s := N G T x) (f := f)
  have iy := card_image_le (s := N G T y) (f := f)
  have hc5 := h.1
  have hne : (N G T x).Nonempty := card_pos.1 (by omega)
  rcases two_or_one f (N G T x) with hd | hd
  · obtain ⟨f1, a0, a1, a2, a3, a4, a5, a6⟩ := two_step h1 h2 hnx hny hxy.ne ∅ Ey
      (by rw [card_empty]; omega) (by omega)
    refine pair_finish h hx hy hxy (by omega) dy hT h3 a6 a1 a4 a5 (by omega) (by omega)
      (by rw [lx]; simp) (low_ok (y := y) h hy hny hTS a0 ey2 a3) (Or.inr ?_) (Or.inl ly)
    refine three_uni (fun w hw => ?_) a0 (by simp) hxy ?_ hne (Or.inl hd)
    · simp [hw]
    · have := card_ins (T := T) hxy; omega
  · have h4 := card_union_le Ey ((N G T x).image f)
    obtain ⟨f1, a0, a1, a2, a3, a4, a5, a6⟩ := two_step h1 h2 hny hnx hxy.ne'
      (Ey ∪ (N G T x).image f) ∅ (by omega) (by rw [card_empty]; omega)
    rw [mem_union, not_or] at a2
    refine pair_finish h hy hx hxy.symm dy (by omega) (hT.trans (Rest_symm S x y)) h3 a6 a1 a4 a5
      (by omega) (by omega) (low_ok (y := y) h hy hny hTS a0 ey2 a2.1)
      (by rw [lx]; simp) (Or.inl ly) (Or.inr ?_)
    refine three_uni (fun w hw => ?_) a0 (by simp) hxy ?_ hne (Or.inr a2.2)
    · simp [hw]
    · have := card_ins' (T := T) hxy.symm; omega

/-- Claim 6, two adjacent vertices of degree three without neighbors of degree two. -/
theorem pair_three_three {S : Finset V} (h : Mini G c S) {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : G.Adj x y) (dx : (N G S x).card = 3) (dy : (N G S y).card = 3) (hc : 6 ≤ c)
    (lx : Lo G S 2 x = ∅) (ly : Lo G S 2 y = ∅) : False := by
  obtain ⟨T, hT⟩ : ∃ T, T = Rest G S x y := ⟨_, rfl⟩
  have sx := split_card h hx hy hxy (by omega) (by omega)
  have sy := split_card h hy hx hxy.symm (by omega) (by omega)
  rw [Rest_symm S y x, ← hT, ly, card_empty] at sy
  rw [← hT, lx, card_empty] at sx
  have hnx : x ∉ T := by rw [hT]; exact (not_mem_rest x y).1
  have hny : y ∉ T := by rw [hT]; exact (not_mem_rest x y).2
  obtain ⟨f, h1, h2, h3⟩ := rest_semi h hx hT
  /- one of the two orders works -/
  have key : ∀ u v, u ∈ S → v ∈ S → G.Adj u v → u ∉ T → v ∉ T → T = Rest G S u v →
      (N G S u).card = 3 → (N G S v).card = 3 → Lo G S 2 u = ∅ → Lo G S 2 v = ∅ →
      (N G T u).card = 2 → (N G T v).card = 2 →
      ((N G T v).image f).card ≤ 1 ∨ (∃ p ∈ N G T u, ∃ q ∈ N G T u, f p ≠ f q) → False := by
    intro u v hu hv huv hnu hnv hT' du dv lu lv cu cv hcase
    have iu := card_image_le (s := N G T u) (f := f)
    have iv := card_image_le (s := N G T v) (f := f)
    have two : ∀ w, ∃ E : Finset (Fin c), E.card ≤ 1 ∧ (E = ∅ ∨ ((N G T w).image f).card ≤ 1) ∧
        ((∃ p ∈ N G T w, ∃ q ∈ N G T w, f p ≠ f q) ∨ (N G T w).image f ⊆ E) ∧
        ((∃ p ∈ N G T w, ∃ q ∈ N G T w, f p ≠ f q) → E = ∅) := by
      intro w
      by_cases hd : ∃ p ∈ N G T w, ∃ q ∈ N G T w, f p ≠ f q
      · exact ⟨∅, by simp, Or.inl rfl, Or.inl hd, fun _ => rfl⟩
      · have hd' := (two_or_one f (N G T w)).resolve_left hd
        exact ⟨_, hd', Or.inr hd', Or.inr Subset.rfl, fun h => absurd h hd⟩
    obtain ⟨Eu, u1, -, u3, u4⟩ := two u
    obtain ⟨Ev, v1, -, v3, -⟩ := two v
    obtain ⟨f1, a0, a1, a2, a3, a4, a5, a6⟩ := two_step h1 h2 hnu hnv huv.ne Ev Eu
      (by omega) (by
        rcases hcase with h5 | h5
        · omega
        · rw [u4 h5, card_empty]; omega)
    refine pair_finish h hu hv huv (by omega) (by omega) hT' h3 a6 a1 a4 a5 (by omega) (by omega)
      (by rw [lu]; simp) (by rw [lv]; simp) (Or.inr ?_) (Or.inr ?_)
    · refine three_uni (fun w hw => ?_) a0 (by simp) huv ?_ (card_pos.1 (by omega))
        (u3.imp id fun h6 h7 => a3 (h6 h7))
      · simp [hw]
      · have := card_ins (T := T) huv; omega
    · refine three_uni (fun w hw => ?_) a0 (by simp) huv.symm ?_ (card_pos.1 (by omega))
        (v3.imp id fun h6 h7 => a2 (h6 h7))
      · simp [hw]
      · have := card_ins' (T := T) huv; omega
  rcases two_or_one f (N G T x) with hd | hd
  · exact key x y hx hy hxy hnx hny hT dx dy lx ly (by omega) (by omega) (Or.inr hd)
  · exact key y x hy hx hxy.symm hny hnx (hT.trans (Rest_symm S x y)) dy dx ly lx (by omega)
      (by omega) (Or.inl hd)

/-! ### Brooks' theorem

By greedy coloring along a cycle, in the spirit of M. Zając, A short proof of Brooks' theorem,
arXiv:1805.11176. -/

section brooks

variable {H : SimpleGraph V} [DecidableRel H.Adj]

/-- Every element of the list except the last has a neighbor later in the list. -/
def Lt (H : SimpleGraph V) : List V → Prop
  | [] => True
  | u :: b => (b = [] ∨ ∃ w ∈ b, H.Adj u w) ∧ Lt H b

theorem lt_app (r : List V) (s : List V) {z : V} (hz : z ∈ s) (hs : Lt H s)
    (hr : (r ++ [z]).IsChain H.Adj) : Lt H (r ++ s) := by
  induction r with
  | nil => exact hs
  | cons u r ih =>
    rw [List.cons_append, List.isChain_cons] at hr
    refine ⟨Or.inr ?_, ih hr.2⟩
    cases r with
    | nil => exact ⟨z, by simpa using hz, hr.1 z (by simp)⟩
    | cons v r => exact ⟨v, by simp, hr.1 v (by simp)⟩

theorem add_one {f : V → Fin c} {A : Finset V} (hf : Pr H f A) {x : V} (hx : x ∉ A)
    (h : ((N H A x).image f).card < c) :
    ∃ f' : V → Fin c, (∀ a ∈ A, f' a = f a) ∧ Pr H f' (insert x A) := by
  obtain ⟨k, hk⟩ := pick _ h
  exact ⟨Function.update f x k, fun a ha => upd_ne hx ha, pr_step hx hf hk⟩

theorem greedy {S : Finset V} (hS : ∀ u ∈ S, (N H S u).card ≤ c) {y : V} (m : List V) :
    ∀ (A : Finset V) (f : V → Fin c), Pr H f A → A ⊆ S → (∀ u ∈ m ++ [y], u ∈ S ∧ u ∉ A) →
    (m ++ [y]).Nodup → Lt H (m ++ [y]) →
    (∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ H.Adj y p ∧ H.Adj y q ∧ f p = f q) →
    ∃ f' : V → Fin c, Pr H f' (A ∪ (m ++ [y]).toFinset) := by
  induction m with
  | nil =>
    intro A f hf hA hm _ _ ⟨p, hp, q, hq, hpq, h1, h2, h3⟩
    obtain ⟨hy, hyA⟩ := hm y (by simp)
    obtain ⟨f', -, h4⟩ := add_one hf hyA (by
      have h5 : ((N H A y).erase q).image f = (N H A y).image f := by
        refine Subset.antisymm (image_subset_image (erase_subset _ _)) fun a ha => ?_
        obtain ⟨w, hw, rfl⟩ := mem_image.1 ha
        by_cases hwq : w = q
        · rw [hwq, ← h3]
          exact mem_image_of_mem _ (mem_erase.2 ⟨hpq, mem_N.2 ⟨hp, h1⟩⟩)
        · exact mem_image_of_mem _ (mem_erase.2 ⟨hwq, hw⟩)
      have hqN : q ∈ N H A y := mem_N.2 ⟨hq, h2⟩
      have h6 := card_erase_of_mem hqN
      have h7 := card_pos.2 ⟨q, hqN⟩
      have h8 := card_le_card (N_mono (G := H) hA y)
      have h9 := hS y hy
      rw [← h5]
      have := card_image_le (s := (N H A y).erase q) (f := f)
      omega)
    refine ⟨f', ?_⟩
    convert h4 using 1
    ext w; simp [or_comm]
  | cons u m ih =>
    intro A f hf hA hm hn hl ⟨p, hp, q, hq, hpq, h1, h2, h3⟩
    obtain ⟨hu, huA⟩ := hm u (by simp)
    rw [List.cons_append] at hm hn hl
    rw [List.nodup_cons] at hn
    obtain ⟨hl1, hl2⟩ := hl
    obtain ⟨w, hw, huw⟩ := hl1.resolve_left (by simp)
    obtain ⟨hwS, hwA⟩ := hm w (List.mem_cons_of_mem _ hw)
    obtain ⟨f1, h4, h5⟩ := add_one hf huA (by
      have h6 : N H A u ⊆ (N H S u).erase w := fun v hv => mem_erase.2
        ⟨by rintro rfl; exact hwA (mem_N.1 hv).1, N_mono hA u hv⟩
      have h7 := card_le_card h6
      have hwN : w ∈ N H S u := mem_N.2 ⟨hwS, huw⟩
      rw [card_erase_of_mem hwN] at h7
      have h8 := card_pos.2 ⟨w, hwN⟩
      have h9 := hS u hu
      have := card_image_le (s := N H A u) (f := f)
      omega)
    obtain ⟨f', h6⟩ := ih (insert u A) f1 h5 (insert_subset hu hA) (fun v hv => by
        obtain ⟨h7, h8⟩ := hm v (List.mem_cons_of_mem _ hv)
        refine ⟨h7, fun h9 => ?_⟩
        rcases mem_insert.1 h9 with rfl | h9
        · exact hn.1 hv
        · exact h8 h9) hn.2 hl2
      ⟨p, mem_insert_of_mem hp, q, mem_insert_of_mem hq, hpq, h1, h2, by rw [h4 p hp, h4 q hq, h3]⟩
    refine ⟨f', ?_⟩
    convert h6 using 1
    ext w; simp; tauto

theorem last_split (p : V → Prop) (l : List V) (h : ∃ z ∈ l, p z) :
    ∃ a z b, l = a ++ z :: b ∧ p z ∧ ∀ w ∈ b, ¬ p w := by
  induction l with
  | nil => simp at h
  | cons u l ih =>
    by_cases h1 : ∃ z ∈ l, p z
    · obtain ⟨a, z, b, rfl, h2, h3⟩ := ih h1
      exact ⟨u :: a, z, b, by simp, h2, h3⟩
    · push_neg at h1
      obtain ⟨z, hz, hp⟩ := h
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨[], z, l, rfl, hp, h1⟩
      · exact absurd hp (h1 z hz)

theorem step_split (p : V → Prop) (x : V) (l : List V) (hx : ¬ p x) (h : ∃ z ∈ l, p z) :
    ∃ a u v b, x :: l = a ++ u :: v :: b ∧ ¬ p u ∧ p v := by
  induction l generalizing x with
  | nil => simp at h
  | cons y l ih =>
    by_cases hy : p y
    · exact ⟨[], x, y, l, rfl, hx, hy⟩
    · obtain ⟨z, hz, hp⟩ := h
      rcases List.mem_cons.1 hz with rfl | hz
      · exact absurd hp hy
      · obtain ⟨a, u, v, b, h1, h2, h3⟩ := ih y hy ⟨z, hz, hp⟩
        exact ⟨x :: a, u, v, b, by rw [h1]; rfl, h2, h3⟩

/-- `l` runs around a cycle: all its rotations are paths. -/
def Cyc (H : SimpleGraph V) (l : List V) : Prop :=
  l.Nodup ∧ ∀ a b, l = a ++ b → (b ++ a).IsChain H.Adj

theorem Cyc.rot {a b : List V} (h : Cyc H (a ++ b)) : Cyc H (b ++ a) := by
  refine ⟨List.nodup_append_comm.1 h.1, fun a' b' e => ?_⟩
  rcases List.append_eq_append_iff.1 e with ⟨d, rfl, rfl⟩ | ⟨d, rfl, rfl⟩
  · have := h.2 d (b' ++ b) (by simp)
    simpa using this
  · have := h.2 (a ++ a') d (by simp)
    simpa using this

theorem cyc_of_chain {x z : V} {a : List V} (hn : (x :: a ++ [z]).Nodup)
    (hc : (x :: a ++ [z]).IsChain H.Adj) (hz : H.Adj z x) : Cyc H (x :: a ++ [z]) := by
  refine ⟨hn, fun a' b' e => ?_⟩
  rw [e, List.isChain_append] at hc
  rw [List.isChain_append]
  refine ⟨hc.2.1, hc.1, fun u hu v hv => ?_⟩
  have h1 : (a' ++ b').head? = some x := by rw [← e]; rfl
  have h2 : (a' ++ b').getLast? = some z := by
    rw [← e]; exact List.getLast?_concat
  have hv' : a'.head? = some v := hv
  have hu' : b'.getLast? = some u := hu
  rw [List.head?_append, hv'] at h1
  rw [List.getLast?_append, hu'] at h2
  simp at h1 h2
  rw [h1, h2]; exact hz

/-- A cycle with a vertex that has no neighbor outside of it. -/
theorem exists_cyc {S : Finset V} (hc : 3 ≤ c)
    (hdeg : ∀ u ∈ S, (N H S u).card = c)
    {v0 : V} (hv0 : v0 ∈ S) : ∃ (x : V) (t C : List V), C = x :: t ∧ Cyc H C ∧ (∀ u ∈ C, u ∈ S) ∧
      ∀ w ∈ S, H.Adj x w → w ∈ C := by
  /- a longest path -/
  let P : ℕ → Prop := fun n => ∃ l : List V, l.length = n ∧ l.Nodup ∧ (∀ u ∈ l, u ∈ S) ∧
    l.IsChain H.Adj ∧ l ≠ []
  have h0 : 0 < c := by omega
  have hP1 : P 1 := ⟨[v0], rfl, by simp, by simpa using hv0, by simp, by simp⟩
  have hPb : ∀ n, P n → n ≤ S.card := by
    rintro n ⟨l, rfl, h1, h2, -⟩
    rw [← List.toFinset_card_of_nodup h1]
    exact card_le_card fun u hu => h2 u (List.mem_toFinset.1 hu)
  classical
  obtain ⟨l, h1, h2, h3, h4, h5⟩ := Nat.findGreatest_spec (hPb 1 hP1) hP1
  have hmax : ∀ n, P n → n ≤ l.length := fun n hn => by
    rw [h1]; exact Nat.le_findGreatest (hPb n hn) hn
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil h5
  have hxS := h3 x (by simp)
  have hnb : ∀ w ∈ S, H.Adj x w → w ∈ t := by
    intro w hw hxw
    by_contra h6
    have := hmax (t.length + 2) ⟨w :: x :: t, by simp, List.nodup_cons.2
      ⟨by rw [List.mem_cons, not_or]; exact ⟨hxw.ne', h6⟩, h2⟩, by
        intro u hu
        rcases List.mem_cons.1 hu with rfl | hu
        · exact hw
        · exact h3 u hu, List.isChain_cons_cons.2 ⟨hxw.symm, h4⟩, by simp⟩
    simp at this
  /- the cycle through the farthest neighbor of the first vertex -/
  obtain ⟨w0, hw0⟩ := card_pos.1 (by rw [hdeg x hxS]; exact h0)
  obtain ⟨a, z, b, rfl, hz, hb⟩ := last_split (fun w => H.Adj x w) t
    ⟨w0, hnb w0 (mem_N.1 hw0).1 (mem_N.1 hw0).2, (mem_N.1 hw0).2⟩
  obtain ⟨C, hC⟩ : ∃ C, C = x :: a ++ [z] := ⟨_, rfl⟩
  have eC : x :: (a ++ z :: b) = C ++ b := by rw [hC]; simp
  rw [eC] at h2 h3 h4
  have cC : Cyc H C := by
    rw [hC]
    refine cyc_of_chain ?_ ?_ hz.symm
    · rw [← hC]; exact (List.nodup_append.1 h2).1
    · rw [← hC]; exact h4.left_of_append
  have hCS : ∀ u ∈ C, u ∈ S := fun u hu => h3 u (List.mem_append_left _ hu)
  have hxC : ∀ w ∈ S, H.Adj x w → w ∈ C := by
    intro w hw hxw
    have h6 := hnb w hw hxw
    rw [hC]
    simp only [List.mem_append, List.mem_cons] at h6 ⊢
    rcases h6 with h6 | rfl | h6
    · tauto
    · tauto
    · exact absurd hxw (hb w h6)
  exact ⟨x, a ++ [z], C, by rw [hC]; simp, cC, hCS, hxC⟩

/-- Some vertex of the cycle has a neighbor outside. -/
theorem case_out {S : Finset V} (hc : 3 ≤ c)
    (hdeg : ∀ u ∈ S, (N H S u).card = c) (hcon : ¬ ∃ f : V → Fin c, Pr H f S)
    {C : List V} (cC : Cyc H C) (hCS : ∀ u ∈ C, u ∈ S)
    {f0 : V → Fin c} (hf0 : Pr H f0 (S \ C.toFinset)) {x : V} {t : List V} (hC : C = x :: t)
    (hxC : ∀ w ∈ S, H.Adj x w → w ∈ C)
    (hout : ∃ u ∈ C, ∃ w ∈ S, w ∉ C ∧ H.Adj u w) : False := by
  have h0 : 0 < c := by omega
  have hS : ∀ u ∈ S, (N H S u).card ≤ c := fun u hu => (hdeg u hu).le
  have hD : ∀ u, u ∈ S \ C.toFinset ↔ u ∈ S ∧ u ∉ C := fun u => by
    rw [mem_sdiff, List.mem_toFinset]
  /- a vertex of the cycle has a neighbor outside -/
  obtain ⟨u0, hu0, hu1⟩ := hout
  have hxP : ¬ ∃ w ∈ S, w ∉ C ∧ H.Adj x w := fun ⟨w, h6, h7, h8⟩ => h7 (hxC w h6 h8)
  obtain ⟨p, u, y, q, e, hu, w, hwS, hwC, hyw⟩ :=
    step_split (fun u => ∃ w ∈ S, w ∉ C ∧ H.Adj u w) x t hxP (by
      refine ⟨u0, ?_, hu1⟩
      rw [hC, List.mem_cons] at hu0
      rcases hu0 with rfl | hu0
      · exact absurd hu1 hxP
      · exact hu0)
  have e' : C = p ++ u :: y :: q := by rw [hC]; exact e
  have cr := cC
  rw [e'] at cr
  have cr := cr.rot
  obtain ⟨r, hr⟩ : ∃ r, r = q ++ p := ⟨_, rfl⟩
  have er : (u :: y :: q) ++ p = u :: y :: r := by rw [hr]; simp
  rw [er] at cr
  have hCm : ∀ v, v ∈ C ↔ v = u ∨ v = y ∨ v ∈ r := fun v => by
    rw [e', hr]; simp only [List.mem_append, List.mem_cons]; tauto
  have huC : u ∈ C := (hCm u).2 (Or.inl rfl)
  have hyC : y ∈ C := (hCm y).2 (Or.inr (Or.inl rfl))
  have nd := cr.1
  rw [List.nodup_cons, List.nodup_cons, List.mem_cons, not_or] at nd
  have huD : u ∉ S \ C.toFinset := fun h => ((hD u).1 h).2 huC
  have hwD : w ∈ S \ C.toFinset := (hD w).2 ⟨hwS, hwC⟩
  have huy : H.Adj u y := by
    have := cr.2 [] _ rfl
    rw [List.append_nil, List.isChain_cons_cons] at this
    exact this.1
  have hpr : Pr H (Function.update f0 u (f0 w)) (insert u (S \ C.toFinset)) := by
    refine pr_step huD hf0 fun h => ?_
    obtain ⟨v, hv, -⟩ := mem_image.1 h
    have h6 := (hD v).1 (mem_N.1 hv).1
    exact hu ⟨v, h6.1, h6.2, (mem_N.1 hv).2⟩
  have hrev : ((y :: r).reverse).IsChain H.Adj := by
    rw [List.isChain_reverse]
    have := cr.2 [] _ rfl
    rw [List.append_nil, List.isChain_cons_cons] at this
    exact this.2.imp fun _ _ h => h.symm
  have em : (y :: r).reverse = r.reverse ++ [y] := by simp
  obtain ⟨f', h6⟩ := greedy hS (y := y) r.reverse _ _ hpr
    (insert_subset (hCS u huC) sdiff_subset) (by
      intro v hv
      have h7 : v = y ∨ v ∈ r := by simpa [or_comm] using hv
      have h8 : v ∈ C := (hCm v).2 (Or.inr h7)
      refine ⟨hCS v h8, fun h9 => ?_⟩
      rcases mem_insert.1 h9 with rfl | h9
      · exact nd.1.elim fun h h' => h7.elim h h'
      · exact ((hD v).1 h9).2 h8)
    (by rw [← em, List.nodup_reverse, List.nodup_cons]; exact nd.2)
    (by
      have := lt_app r.reverse [y] (H := H) (z := y) (by simp) (by simp [Lt]) (by rwa [← em])
      exact this)
    ⟨u, mem_insert_self _ _, w, mem_insert_of_mem hwD, by rintro rfl; exact hwC huC, huy.symm,
      hyw, by rw [Function.update_self, upd_ne huD hwD]⟩
  refine hcon ⟨f', ?_⟩
  convert h6 using 1
  ext v
  simp only [mem_union, mem_insert, hD, List.mem_toFinset, List.mem_append, List.mem_reverse,
    List.mem_singleton]
  have h7 := hCm v
  constructor
  · intro h8; by_cases h9 : v ∈ C
    · tauto
    · exact Or.inl (Or.inr ⟨h8, h9⟩)
  · rintro ((rfl | h8) | h8)
    · exact hCS _ huC
    · exact h8.1
    · exact hCS v (h7.2 (by tauto))

/-- The cycle spans a clique. -/
theorem case_clique {S : Finset V} (hc : 3 ≤ c)
    (hdeg : ∀ u ∈ S, (N H S u).card = c) (hcon : ¬ ∃ f : V → Fin c, Pr H f S)
    {C : List V} (hCS : ∀ u ∈ C, u ∈ S)
    {f0 : V → Fin c} (hf0 : Pr H f0 (S \ C.toFinset)) (hin : ∀ u ∈ C, ∀ w ∈ S, H.Adj u w → w ∈ C)
    (hK : ∀ K ⊆ S, (∀ u ∈ K, ∀ v ∈ K, u ≠ v → H.Adj u v) → K.card ≤ c)
    (hcl : ∀ u ∈ C.toFinset, ∀ v ∈ C.toFinset, u ≠ v → H.Adj u v) : False := by
  have h0 : 0 < c := by omega
  have hS : ∀ u ∈ S, (N H S u).card ≤ c := fun u hu => (hdeg u hu).le
  have hD : ∀ u, u ∈ S \ C.toFinset ↔ u ∈ S ∧ u ∉ C := fun u => by
    rw [mem_sdiff, List.mem_toFinset]
  have h6 := hK C.toFinset (fun u hu => hCS u (List.mem_toFinset.1 hu)) hcl
  obtain ⟨g, hg⟩ : ∃ g : V → Fin c, Set.InjOn g C.toFinset := by
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := C.toFinset) (β := Fin c)
      (by rw [Fintype.card_coe, Fintype.card_fin]; exact h6)
    refine ⟨fun v => if hv : v ∈ C.toFinset then g ⟨v, hv⟩ else ⟨0, h0⟩, fun u hu v hv e => ?_⟩
    have hu' : u ∈ C.toFinset := hu
    have hv' : v ∈ C.toFinset := hv
    simp only [dif_pos hu', dif_pos hv'] at e
    exact congrArg Subtype.val (g.injective e)
  refine hcon ⟨fun v => if v ∈ C then g v else f0 v, fun u hu v hv huv => ?_⟩
  by_cases h7 : u ∈ C
  · have h8 := hin u h7 v hv huv
    simp only [if_pos h7, if_pos h8]
    exact fun e => huv.ne (hg (by simpa using h7) (by simpa using h8) e)
  · have h8 : v ∉ C := fun h8 => h7 (hin v h8 u hu huv.symm)
    simp only [if_neg h7, if_neg h8]
    exact hf0 u ((hD u).2 ⟨hu, h7⟩) v ((hD v).2 ⟨hv, h8⟩) huv

/-- Two vertices of the cycle with the same color, the rest in a good order. -/
theorem case_finish {S : Finset V} (hc : 3 ≤ c)
    (hdeg : ∀ u ∈ S, (N H S u).card = c) (hcon : ¬ ∃ f : V → Fin c, Pr H f S)
    {C : List V} (hCS : ∀ u ∈ C, u ∈ S)
    {f0 : V → Fin c} (hf0 : Pr H f0 (S \ C.toFinset)) (hin : ∀ u ∈ C, ∀ w ∈ S, H.Adj u w → w ∈ C)
    (y u w : V) (m : List V) (hy : y ∈ C) (hu : u ∈ C) (hw : w ∈ C) (hyu : H.Adj y u)
    (hyw : H.Adj y w) (huw : ¬ H.Adj u w) (hne : u ≠ w) (hnd : (m ++ [y]).Nodup)
    (hCm : ∀ v, v ∈ C ↔ v = u ∨ v = w ∨ v ∈ m ++ [y]) (hum : u ∉ m ++ [y]) (hwm : w ∉ m ++ [y])
    (hlt : Lt H (m ++ [y])) : False := by
  have h0 : 0 < c := by omega
  have hS : ∀ u ∈ S, (N H S u).card ≤ c := fun u hu => (hdeg u hu).le
  have hD : ∀ u, u ∈ S \ C.toFinset ↔ u ∈ S ∧ u ∉ C := fun u => by
    rw [mem_sdiff, List.mem_toFinset]
  let f1 : V → Fin c := fun v => if v ∈ C then ⟨0, h0⟩ else f0 v
  have hpr : Pr H f1 ({u, w} ∪ (S \ C.toFinset)) := by
    intro p hp q hq hpq
    have hpS : p ∈ S := by
      rcases mem_union.1 hp with h | h
      · rcases mem_insert.1 h with rfl | h
        · exact hCS _ hu
        · rw [mem_singleton.1 h]; exact hCS _ hw
      · exact ((hD p).1 h).1
    have hqS : q ∈ S := by
      rcases mem_union.1 hq with h | h
      · rcases mem_insert.1 h with rfl | h
        · exact hCS _ hu
        · rw [mem_singleton.1 h]; exact hCS _ hw
      · exact ((hD q).1 h).1
    by_cases h7 : p ∈ C
    · have h8 := hin p h7 q hqS hpq
      have h9 : p = u ∨ p = w := by
        rcases mem_union.1 hp with h | h
        · simpa using h
        · exact absurd h7 ((hD p).1 h).2
      have h10 : q = u ∨ q = w := by
        rcases mem_union.1 hq with h | h
        · simpa using h
        · exact absurd h8 ((hD q).1 h).2
      rcases h9 with rfl | rfl <;> rcases h10 with rfl | rfl
      · exact absurd hpq (H.loopless.irrefl _)
      · exact absurd hpq huw
      · exact absurd hpq.symm huw
      · exact absurd hpq (H.loopless.irrefl _)
    · have h8 : q ∉ C := fun h8 => h7 (hin q h8 p hpS hpq.symm)
      simp only [f1, if_neg h7, if_neg h8]
      exact hf0 p ((hD p).2 ⟨hpS, h7⟩) q ((hD q).2 ⟨hqS, h8⟩) hpq
  obtain ⟨f', h6⟩ := greedy hS (y := y) m _ _ hpr (by
      intro v hv
      rcases mem_union.1 hv with h | h
      · rcases mem_insert.1 h with rfl | h
        · exact hCS _ hu
        · rw [mem_singleton.1 h]; exact hCS _ hw
      · exact ((hD v).1 h).1) (by
      intro v hv
      have h8 : v ∈ C := (hCm v).2 (Or.inr (Or.inr hv))
      refine ⟨hCS v h8, fun h9 => ?_⟩
      rcases mem_union.1 h9 with h | h
      · rcases mem_insert.1 h with rfl | h
        · exact hum hv
        · rw [mem_singleton.1 h] at hv; exact hwm hv
      · exact ((hD v).1 h).2 h8) hnd hlt
    ⟨u, by simp, w, by simp, hne, hyu, hyw, by simp only [f1, if_pos hu, if_pos hw]⟩
  refine hcon ⟨f', ?_⟩
  convert h6 using 1
  ext v
  have h7 := hCm v
  simp only [mem_union, mem_insert, hD, List.mem_toFinset, mem_singleton]
  constructor
  · intro h8; by_cases h9 : v ∈ C
    · tauto
    · exact Or.inl (Or.inr ⟨h8, h9⟩)
  · rintro ((h8 | h8) | h8)
    · exact hCS v (h7.2 (by tauto))
    · exact h8.1
    · exact hCS v (h7.2 (by tauto))

theorem rot_mem {C : List V} : ∀ l l' : List V, C = l ++ l' → ∀ v, v ∈ C ↔ v ∈ l' ++ l :=
  fun l l' e v => by rw [e]; simp only [List.mem_append]; tauto

/-- Two vertices at distance two on the cycle are not adjacent. -/
theorem case_two {S : Finset V} (hc : 3 ≤ c)
    (hdeg : ∀ u ∈ S, (N H S u).card = c) (hcon : ¬ ∃ f : V → Fin c, Pr H f S)
    {C : List V} (cC : Cyc H C) (hCS : ∀ u ∈ C, u ∈ S)
    {f0 : V → Fin c} (hf0 : Pr H f0 (S \ C.toFinset)) (hin : ∀ u ∈ C, ∀ w ∈ S, H.Adj u w → w ∈ C)
    (hsq : ∃ l l' y u r p, C = l ++ l' ∧ l' ++ l = y :: u :: (r ++ [p]) ∧ ¬ H.Adj u p) : False := by
  /- two vertices at distance two on the cycle are not adjacent -/
  obtain ⟨l, l', y, u, r, p, e, e', hup⟩ := hsq
  have cr := cC
  rw [e] at cr
  have cr := cr.rot
  have hm := rot_mem l l' e
  rw [e'] at cr hm
  have nd := cr.1
  have ch := cr.2 [] _ rfl
  rw [List.append_nil, List.isChain_cons_cons, List.isChain_cons] at ch
  have hpy : H.Adj p y := by
    have := cr.2 (y :: u :: r) [p] (by simp)
    rw [List.singleton_append, List.isChain_cons_cons] at this
    exact this.1
  have hyC : y ∈ C := (hm y).2 (by simp)
  have huC : u ∈ C := (hm u).2 (by simp)
  have hpC : p ∈ C := (hm p).2 (by simp)
  /- a third neighbor of `y` -/
  obtain ⟨z', hz1, hz2, hz3⟩ : ∃ z' ∈ N H S y, z' ≠ u ∧ z' ≠ p := by
    by_contra h6
    push_neg at h6
    have h7 : N H S y ⊆ {u, p} := fun v hv => by
      by_cases h8 : v = u
      · simp [h8]
      · simp [h6 v hv h8]
    have h8 := (card_le_card h7).trans card_le_two
    rw [hdeg y (hCS y hyC)] at h8
    omega
  have hz1 := mem_N.1 hz1
  have hzr : z' ∈ r := by
    have h6 := (hm z').1 (hin y hyC z' hz1.1 hz1.2)
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h6
    rcases h6 with h6 | h6 | h6 | h6
    · exact absurd h6 hz1.2.ne'
    · exact absurd h6 hz2
    · exact h6
    · exact absurd h6 hz3
  obtain ⟨r1, r2, rfl⟩ := List.append_of_mem hzr
  have ch2 : (r1 ++ [z']).IsChain H.Adj ∧ (z' :: r2).IsChain H.Adj := by
    have h6 := ch.2.2.left_of_append
    rw [List.isChain_split] at h6
    exact h6
  have em : (r1 ++ (r2.reverse ++ [z'])) ++ [y] = r1 ++ (r2.reverse ++ [z', y]) := by simp
  simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false, not_or, List.nodup_nil] at nd
  refine case_finish hc hdeg hcon hCS hf0 hin y u p (r1 ++ (r2.reverse ++ [z'])) hyC huC hpC ch.1 hpy.symm hup ?_ ?_ ?_ ?_ ?_ ?_
  · rintro rfl; exact nd.2.1.2 rfl
  · simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, List.mem_reverse, List.nodup_reverse]
    grind
  · intro v
    rw [hm v]
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, List.mem_reverse]
    tauto
  · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, List.mem_reverse]
    grind
  · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, List.mem_reverse]
    grind
  · rw [em]
    refine lt_app r1 _ (z := z') (by simp) ?_ ch2.1
    refine lt_app r2.reverse _ (z := z') (by simp) ?_ ?_
    · exact ⟨Or.inr ⟨y, by simp, hz1.2.symm⟩, by simp [Lt]⟩
    · rw [← List.reverse_cons, List.isChain_reverse]
      exact ch2.2.imp fun _ _ h => h.symm

/-- All vertices at distance two on the cycle are adjacent. -/
theorem case_square {S : Finset V} (hc : 3 ≤ c)
    (hdeg : ∀ u ∈ S, (N H S u).card = c) (hcon : ¬ ∃ f : V → Fin c, Pr H f S)
    {C : List V} (cC : Cyc H C) (hCS : ∀ u ∈ C, u ∈ S)
    {f0 : V → Fin c} (hf0 : Pr H f0 (S \ C.toFinset)) (hin : ∀ u ∈ C, ∀ w ∈ S, H.Adj u w → w ∈ C)
    (hcl : ¬ ∀ u ∈ C.toFinset, ∀ v ∈ C.toFinset, u ≠ v → H.Adj u v)
    (hsq : ¬ ∃ l l' y u r p, C = l ++ l' ∧ l' ++ l = y :: u :: (r ++ [p]) ∧ ¬ H.Adj u p) : False := by
  push_neg at hsq
  obtain ⟨l, l', y, u, r, w, e, e', hwr, hyw, huw⟩ : ∃ l l' y u r w, C = l ++ l' ∧
      l' ++ l = y :: u :: r ∧ w ∈ r ∧ H.Adj y w ∧ ¬ H.Adj u w := by
    by_contra h6
    push_neg at h6
    refine hcl fun s hs v hv hsv => ?_
    rw [List.mem_toFinset] at hs hv
    obtain ⟨l, l', e⟩ := List.append_of_mem hs
    have hv' := (rot_mem l (s :: l') e v).1 hv
    by_contra hcon2
    obtain ⟨a', y, u, b', e2, h7, h8⟩ := step_split (fun v => ¬ (v = s ∨ H.Adj s v)) s (l' ++ l)
      (by simp) ⟨v, by
        rw [List.cons_append, List.mem_cons] at hv'
        exact hv'.resolve_left hsv.symm, by
          rw [not_or]; exact ⟨hsv.symm, hcon2⟩⟩
    rw [not_not] at h7
    rw [not_or] at h8
    /- rotate so that `y` comes first -/
    have e3 : ∃ d d', C = d ++ d' ∧ d' ++ d = y :: u :: (b' ++ a') := by
      have e4 : s :: l' ++ l = a' ++ y :: u :: b' := e2
      rcases List.append_eq_append_iff.1 e4 with ⟨d, h9, h10⟩ | ⟨d, h9, h10⟩
      · exact ⟨d, y :: u :: b' ++ (s :: l'), by rw [e, h10]; simp, by rw [h9]; simp⟩
      · exact ⟨l ++ a', d, by rw [e, h9]; simp, by rw [← List.append_assoc, ← h10]; simp⟩
    obtain ⟨d, d', h9, h10⟩ := e3
    have hsC := (rot_mem d d' h9 s).1 hs
    have cr := cC
    rw [h9] at cr
    have cr := cr.rot
    rw [h10] at hsC cr
    have ch := cr.2 [] _ rfl
    rw [List.append_nil, List.isChain_cons_cons] at ch
    rcases h7 with rfl | h7
    · exact h8.2 ch.1
    rcases List.mem_cons.1 hsC with rfl | hsC
    · exact H.loopless.irrefl _ h7
    rcases List.mem_cons.1 hsC with rfl | hsC
    · exact h8.1 rfl
    exact h8.2 (h6 d d' y u _ s h9 h10 hsC h7.symm).symm
  have cr := cC
  rw [e] at cr
  have cr := cr.rot
  have hm := rot_mem l l' e
  rw [e'] at cr hm
  obtain ⟨r1, r2, rfl⟩ := List.append_of_mem hwr
  have nd := cr.1
  have ch := cr.2 [] _ rfl
  rw [List.append_nil, List.isChain_cons_cons] at ch
  have ch2 : ((r2 ++ [y])).IsChain H.Adj := by
    have := cr.2 (y :: u :: (r1 ++ [w])) r2 (by simp)
    rw [List.isChain_append] at this ⊢
    exact ⟨this.1, by simp, fun a ha b hb => this.2.2 a ha b (by simpa using hb)⟩
  have hyC : y ∈ C := (hm y).2 (by simp)
  have huC : u ∈ C := (hm u).2 (by simp)
  have hwC : w ∈ C := (hm w).2 (by simp)
  simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false, not_or, List.nodup_nil] at nd
  refine case_finish hc hdeg hcon hCS hf0 hin y u w (r1 ++ r2) hyC huC hwC ch.1 hyw huw ?_ ?_ ?_ ?_ ?_ ?_
  · rintro rfl; exact (nd.2.1).2.1 rfl
  · simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false, not_or, List.nodup_nil]
    grind
  · intro v
    rw [hm v]
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    tauto
  · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    grind
  · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    grind
  · rw [List.append_assoc]
    obtain ⟨g, r3, hg⟩ := List.exists_cons_of_ne_nil (show r2 ++ [y] ≠ [] by simp)
    have hs : Lt H (r2 ++ [y]) := lt_app r2 [y] (z := y) (by simp) (by simp [Lt]) ch2
    refine lt_app r1 _ (z := g) (by rw [hg]; simp) hs ?_
    have ch3 := ch.2.right_of_append (l₁ := [u])
    have ch4 := (List.isChain_split.1 ch3).1.left_of_append
    rw [List.isChain_append]
    refine ⟨ch4, by simp, fun p hp q hq => ?_⟩
    have hq' : q = g := by simpa using hq.symm
    subst hq'
    /- `p`, `w`, `q` are consecutive on the cycle -/
    have hp' : r1.getLast? = some p := hp
    obtain ⟨r1', rfl⟩ : ∃ r1', r1 = r1' ++ [p] := by
      have hne : r1 ≠ [] := by rintro rfl; simp at hp'
      rw [List.getLast?_eq_some_getLast hne] at hp'
      exact ⟨r1.dropLast, by rw [← Option.some.inj hp', List.dropLast_append_getLast]⟩
    have key : ∃ d d', C = d ++ d' ∧ ∃ r4, d' ++ d = w :: q :: (r4 ++ [p]) := by
      have e4 : l' ++ l = (y :: u :: (r1' ++ [p])) ++ (w :: r2) := by rw [e']; simp
      have e5 : ∃ r4, (w :: r2) ++ (y :: u :: (r1' ++ [p])) = w :: q :: (r4 ++ [p]) := by
        have : (w :: r2) ++ (y :: u :: (r1' ++ [p])) = w :: ((r2 ++ [y]) ++ (u :: (r1' ++ [p]))) := by
          simp
        rw [this, hg]
        exact ⟨r3 ++ (u :: r1'), by simp⟩
      obtain ⟨r4, h9⟩ := e5
      rcases List.append_eq_append_iff.1 e4 with ⟨d, h10, h11⟩ | ⟨d, h10, h11⟩
      · exact ⟨d, (w :: r2) ++ l', by rw [e, h11]; simp, r4, by
          rw [← h9, h10]; simp⟩
      · exact ⟨l ++ (y :: u :: (r1' ++ [p])), d, by rw [e, h10]; simp, r4, by
          rw [← h9, h11]; simp⟩
    obtain ⟨d, d', h9, r4, h10⟩ := key
    exact (hsq d d' w q r4 p h9 h10).symm


/-- Brooks' theorem for the subgraph induced on `S`. -/
theorem brooks (hc : 3 ≤ c) (k : ℕ) : ∀ S : Finset V, S.card = k →
    (∀ u ∈ S, (N H S u).card ≤ c) →
    (∀ K ⊆ S, (∀ u ∈ K, ∀ v ∈ K, u ≠ v → H.Adj u v) → K.card ≤ c) → ∃ f : V → Fin c, Pr H f S := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro S hk hS hK
  have ih' : ∀ T ⊂ S, ∃ f : V → Fin c, Pr H f T := fun T hT => ih T.card
    (by rw [← hk]; exact card_lt_card hT) T rfl
    (fun u hu => (card_le_card (N_mono hT.1 u)).trans (hS u (hT.1 hu)))
    fun K hKT => hK K (hKT.trans hT.1)
  by_contra hcon
  have h0 : 0 < c := by omega
  /- all degrees are equal to `c` -/
  have hdeg : ∀ u ∈ S, (N H S u).card = c := by
    intro u hu
    refine le_antisymm (hS u hu) ?_
    by_contra hlt
    obtain ⟨f, hf⟩ := ih' (S.erase u) (erase_ssubset hu)
    have hi : insert u (S.erase u) = S := insert_erase hu
    obtain ⟨f', -, h1⟩ := add_one hf (notMem_erase u S) (by
      have h2 := card_le_card (N_mono (G := H) (erase_subset u S) u)
      have := card_image_le (s := N H (S.erase u) u) (f := f)
      omega)
    exact hcon ⟨f', by rwa [hi] at h1⟩
  obtain ⟨v0, hv0⟩ : S.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    exact hcon ⟨fun _ => ⟨0, h0⟩, by simp [Pr]⟩
  obtain ⟨x, t, C, hC, cC, hCS, hxC⟩ := exists_cyc hc hdeg hv0
  have hxmem : x ∈ C := by rw [hC]; simp
  obtain ⟨f0, hf0⟩ := ih' (S \ C.toFinset) (by
    refine Finset.ssubset_iff_subset_ne.2 ⟨sdiff_subset, fun e => ?_⟩
    have : x ∈ S \ C.toFinset := by rw [e]; exact hCS x hxmem
    exact (mem_sdiff.1 this).2 (List.mem_toFinset.2 hxmem))
  by_cases hout : ∃ u ∈ C, ∃ w ∈ S, w ∉ C ∧ H.Adj u w
  · exact case_out hc hdeg hcon cC hCS hf0 hC hxC hout
  push_neg at hout
  have hin : ∀ u ∈ C, ∀ w ∈ S, H.Adj u w → w ∈ C := fun u hu w hw h => by
    by_contra h6; exact hout u hu w hw h6 h
  by_cases hcl : ∀ u ∈ C.toFinset, ∀ v ∈ C.toFinset, u ≠ v → H.Adj u v
  · exact case_clique hc hdeg hcon hCS hf0 hin hK hcl
  by_cases hsq : ∃ l l' y u r p, C = l ++ l' ∧ l' ++ l = y :: u :: (r ++ [p]) ∧ ¬ H.Adj u p
  · exact case_two hc hdeg hcon cC hCS hf0 hin hsq
  · exact case_square hc hdeg hcon cC hCS hf0 hin hcl hsq

end brooks

/-! ### Counting -/

/-- Moving charges along edges: if every vertex ends with at least `t`, all end with exactly `t`. -/
theorem discharge {S : Finset V} (m t : ℤ) (w : V → V → ℤ)
    (h1 : ∀ v ∈ S, t ≤ m * (N G S v).card + ∑ u ∈ N G S v, (w u v - w v u))
    (h2 : m * ∑ v ∈ S, ((N G S v).card : ℤ) ≤ t * S.card) :
    ∀ v ∈ S, m * (N G S v).card + ∑ u ∈ N G S v, (w u v - w v u) = t := by
  have h3 : ∑ v ∈ S, ∑ u ∈ N G S v, (w u v - w v u) = 0 := by
    simp only [sum_sub_distrib]
    rw [sub_eq_zero]
    refine sum_comm' fun v u => ?_
    simp only [mem_N]
    exact ⟨fun ⟨a, b, d⟩ => ⟨⟨a, d.symm⟩, b⟩, fun ⟨⟨a, d⟩, b⟩ => ⟨a, b, d.symm⟩⟩
  have h4 : ∑ v ∈ S, (m * (N G S v).card + ∑ u ∈ N G S v, (w u v - w v u)) ≤ ∑ v ∈ S, t := by
    rw [sum_add_distrib, h3, add_zero, ← mul_sum, sum_const, nsmul_eq_mul, mul_comm (S.card : ℤ)]
    exact h2
  have h5 := (sum_eq_sum_iff_of_le h1).1 (le_antisymm (sum_le_sum h1) h4)
  exact fun v hv => (h5 v hv).symm

/-- The structure of a minimal set: every vertex has degree 2, or has degree `c` and only neighbors of
degree 2. -/
def Fin2 (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (S : Finset V) : Prop :=
  ∀ v ∈ S, (N G S v).card = 2 ∨
    ((N G S v).card = c ∧ ∀ u ∈ N G S v, (N G S u).card = 2)

theorem Lo_sub (S : Finset V) (k : ℕ) (v : V) : Lo G S k v ⊆ N G S v := filter_subset _ _

theorem Lo_two {S : Finset V} (h : Mini G c S) {v u : V} (hu : u ∈ N G S v) :
    u ∈ Lo G S 2 v ↔ (N G S u).card = 2 := by
  have h1 := mini_deg h (mem_N.1 hu).1
  rw [mem_Lo]
  constructor
  · intro h2; have := h2.2; omega
  · intro h2; exact ⟨mem_N.1 hu, h2.le⟩

theorem sum_two {S : Finset V} (h : Mini G c S) (v : V) (a : ℤ) :
    ∑ u ∈ N G S v, (if (N G S u).card = 2 then a else 0) = a * (Lo G S 2 v).card := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 3
  ext u
  rw [mem_filter]
  constructor
  · rintro ⟨h1, h2⟩; exact (Lo_two h h1).2 h2
  · intro h1; exact ⟨Lo_sub _ _ _ h1, (Lo_two h (Lo_sub _ _ _ h1)).1 h1⟩

theorem fin_of_lo {S : Finset V} (h : Mini G c S) {v : V}
    (h1 : (Lo G S 2 v).card = (N G S v).card) : ∀ u ∈ N G S v, (N G S u).card = 2 := by
  have h2 := eq_of_subset_of_card_le (Lo_sub (G := G) S 2 v) h1.ge
  intro u hu
  exact (Lo_two h hu).1 (by rw [h2]; exact hu)

theorem not_two_nb {S : Finset V} (h : Mini G c S) {v u : V} (hv : v ∈ S)
    (h1 : (N G S v).card = 2) (hu : u ∈ N G S v) : (N G S u).card ≠ 2 := fun h2 =>
  mini_indep h hv (mem_N.1 hu).1 (mem_N.1 hu).2 h1 h2

/-- Six colors. -/
theorem count_six {S : Finset V} (h : Mini G c S) (hc : c = 6)
    (hm : (c + 2) * ∑ v ∈ S, (N G S v).card ≤ 4 * c * S.card) : Fin2 G c S := by
  subst hc
  have low : ∀ v ∈ S, (Lo G S 2 v).card = 0 ∨ 6 + (Lo G S 2 v).card ≤ 2 * (N G S v).card := by
    intro v hv
    rcases (Lo G S 2 v).eq_empty_or_nonempty with h1 | h1
    · exact Or.inl (by simp [h1])
    · exact Or.inr (mini_low h (Or.inl rfl) hv h1)
  have big : ∀ v ∈ S, (N G S v).card ≠ 2 →
      ∑ u ∈ N G S v, ((if (N G S v).card = 2 then (1 : ℤ) else 0) -
        (if (N G S u).card = 2 then 1 else 0)) = - (Lo G S 2 v).card := by
    intro v _ hd
    rw [sum_sub_distrib, sum_two h v 1]
    simp [hd]
  have key := discharge (G := G) (S := S) 2 6 (fun _ u => if (N G S u).card = 2 then 1 else 0) (by
    intro v hv
    have h2 := mini_deg h hv
    by_cases hd : (N G S v).card = 2
    · have : ∑ u ∈ N G S v, ((if (N G S v).card = 2 then (1 : ℤ) else 0) -
          (if (N G S u).card = 2 then 1 else 0)) = ∑ u ∈ N G S v, 1 :=
        sum_congr rfl fun u hu => by rw [if_pos hd, if_neg (not_two_nb h hv hd hu)]; rfl
      rw [this, sum_const, hd]; norm_num
    · rw [big v hv hd]
      have := low v hv
      omega) (by
    have : (8 : ℤ) * ∑ v ∈ S, ((N G S v).card : ℤ) ≤ 24 * S.card := by exact_mod_cast hm
    linarith)
  have eqn : ∀ v ∈ S, (N G S v).card ≠ 2 → (Lo G S 2 v).card + 6 = 2 * (N G S v).card := by
    intro v hv hd
    have := key v hv
    rw [big v hv hd] at this
    omega
  intro v hv
  by_cases hd : (N G S v).card = 2
  · exact Or.inl hd
  right
  have e1 := eqn v hv hd
  have d1 := mini_deg h hv
  by_cases hall : (Lo G S 2 v).card = (N G S v).card
  · exact ⟨by omega, fin_of_lo h hall⟩
  exfalso
  have hlt : (Lo G S 2 v).card < (N G S v).card :=
    lt_of_le_of_ne (card_le_card (Lo_sub _ _ _)) hall
  obtain ⟨u, hu, hu2⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hu1 := mem_N.1 hu
  have du : (N G S u).card ≠ 2 := fun h3 => hu2 ((Lo_two h hu).2 h3)
  have e2 := eqn u hu1.1 du
  have d2 := mini_deg h hu1.1
  have hvu : v ∈ N G S u := mem_N.2 ⟨hv, hu1.2.symm⟩
  have hlt2 : (Lo G S 2 u).card < (N G S u).card := by
    refine card_lt_card ((Finset.ssubset_iff_of_subset (Lo_sub _ _ _)).2 ⟨v, hvu, fun h3 => ?_⟩)
    exact hd ((Lo_two h hvu).1 h3)
  rcases (Lo G S 2 v).eq_empty_or_nonempty with lv | lv
  · have : (Lo G S 2 v).card = 0 := by rw [lv]; rfl
    rcases (Lo G S 2 u).eq_empty_or_nonempty with lu | lu
    · have : (Lo G S 2 u).card = 0 := by rw [lu]; rfl
      exact pair_three_three h hv hu1.1 hu1.2 (by omega) (by omega) le_rfl lv lu
    · exact pair_three h hv hu1.1 hu1.2 (by omega) (by omega) le_rfl lv lu (by omega)
  · rcases (Lo G S 2 u).eq_empty_or_nonempty with lu | lu
    · have : (Lo G S 2 u).card = 0 := by rw [lu]; rfl
      exact pair_three h hu1.1 hv hu1.2.symm (by omega) (by omega) le_rfl lu lv (by omega)
    · exact pair_low h hv hu1.1 hu1.2 (by omega) (by omega) le_rfl lv lu (by omega) (by omega)

/-- Five colors. -/
theorem count_five {S : Finset V} (h : Mini G c S) (hc : c = 5)
    (hm : (c + 2) * ∑ v ∈ S, (N G S v).card ≤ 4 * c * S.card) : Fin2 G c S := by
  subst hc
  let D : V → Prop := fun v => ((N G S v).card = 3 ∧ (Lo G S 2 v).card = 1) ∨
    ((N G S v).card = 4 ∧ (Lo G S 2 v).card = 3)
  have hDdec : DecidablePred D := fun v => by unfold D; infer_instance
  have low : ∀ v ∈ S, (Lo G S 2 v).card = 0 ∨ 5 + (Lo G S 2 v).card ≤ 2 * (N G S v).card := by
    intro v hv
    rcases (Lo G S 2 v).eq_empty_or_nonempty with h1 | h1
    · exact Or.inl (by simp [h1])
    · exact Or.inr (mini_low h (Or.inl rfl) hv h1)
  /- neighbors of deficient vertices -/
  have nbD : ∀ v ∈ S, ∀ u ∈ N G S v, D u → 2 < (N G S v).card →
      ((Lo G S 2 v).card = 0 ∧ 4 ≤ (N G S v).card) ∨
        ((Lo G S 2 v).card + 7 ≤ 2 * (N G S v).card) := by
    intro v hv u hu hD hd
    have hu1 := mem_N.1 hu
    have hDu : 2 < (N G S u).card ∧ 0 < (Lo G S 2 u).card ∧
        2 * (N G S u).card ≤ (Lo G S 2 u).card + 5 := by
      rcases hD with h1 | h1 <;> omega
    have lu := card_pos.1 hDu.2.1
    rcases (Lo G S 2 v).eq_empty_or_nonempty with lv | lv
    · refine Or.inl ⟨by rw [lv]; rfl, ?_⟩
      by_contra h3
      exact pair_three h hv hu1.1 hu1.2 (by omega) hDu.1 (by norm_num) lv lu hDu.2.2
    · refine Or.inr ?_
      by_contra h3
      exact pair_low h hv hu1.1 hu1.2 hd hDu.1 (by norm_num) lv lu (by omega) hDu.2.2
  let w : V → V → ℤ := fun v u => if (N G S u).card = 2 then 9 else
    if 2 < (N G S v).card ∧ D u then 4 else 0
  /- the final charge of a vertex of degree at least 3 -/
  have big : ∀ v ∈ S, (N G S v).card ≠ 2 → 60 ≤ 21 * ((N G S v).card : ℤ) +
      ∑ u ∈ N G S v, (w u v - w v u) ∧ (21 * ((N G S v).card : ℤ) +
      ∑ u ∈ N G S v, (w u v - w v u) = 60 → (N G S v).card = 5 ∧ (Lo G S 2 v).card = 5) := by
    intro v hv hd
    have hd2 := mini_deg h hv
    have hd3 : 2 < (N G S v).card := by omega
    have hle := card_le_card (Lo_sub (G := G) S 2 v)
    have hlow := low v hv
    have hsplit : ∑ u ∈ N G S v, (w u v - w v u) =
        ∑ u ∈ N G S v \ Lo G S 2 v, (w u v - w v u) + ∑ u ∈ Lo G S 2 v, (w u v - w v u) :=
      (sum_sdiff (Lo_sub _ _ _)).symm
    have hs2 : ∑ u ∈ Lo G S 2 v, (w u v - w v u) = - 9 * (Lo G S 2 v).card := by
      have : ∑ u ∈ Lo G S 2 v, (w u v - w v u) = ∑ u ∈ Lo G S 2 v, (-9 : ℤ) := by
        refine sum_congr rfl fun u hu => ?_
        have h3 := (Lo_two h (Lo_sub _ _ _ hu)).1 hu
        simp only [w, if_neg hd, if_pos h3, h3]
        norm_num
      rw [this, sum_const, nsmul_eq_mul]; ring
    have hcard : ((N G S v \ Lo G S 2 v).card : ℤ) = (N G S v).card - (Lo G S 2 v).card := by
      rw [card_sdiff_of_subset (Lo_sub _ _ _)]; omega
    have hdu : ∀ u ∈ N G S v \ Lo G S 2 v, (N G S u).card ≠ 2 ∧ 2 < (N G S u).card := by
      intro u hu
      obtain ⟨h3, h4⟩ := mem_sdiff.1 hu
      have h5 : (N G S u).card ≠ 2 := fun h6 => h4 ((Lo_two h h3).2 h6)
      have := mini_deg h (mem_N.1 h3).1
      exact ⟨h5, by omega⟩
    by_cases hDv : D v
    · /- deficient vertices only receive -/
      have hs1 : ∑ u ∈ N G S v \ Lo G S 2 v, (w u v - w v u) =
          4 * ((N G S v).card - (Lo G S 2 v).card) := by
        have : ∑ u ∈ N G S v \ Lo G S 2 v, (w u v - w v u) =
            ∑ u ∈ N G S v \ Lo G S 2 v, (4 : ℤ) := by
          refine sum_congr rfl fun u hu => ?_
          obtain ⟨h3, h4⟩ := hdu u hu
          have h5 : ¬ D u := fun h5 => by
            have h6 := nbD v hv u (mem_sdiff.1 hu).1 h5 hd3
            rcases hDv with h7 | h7 <;> omega
          simp only [w, if_neg hd, if_neg h3, h5, hDv, h4, and_true, and_false, if_true, if_false]
          norm_num
        rw [this, sum_const, nsmul_eq_mul, hcard]; ring
      rw [hsplit, hs1, hs2]
      rcases hDv with h7 | h7
      · rw [h7.1, h7.2]; norm_num
      · rw [h7.1, h7.2]; norm_num
    · by_cases hex : ∃ u ∈ N G S v, D u
      · obtain ⟨u0, hu0, hD0⟩ := hex
        have h6 := nbD v hv u0 hu0 hD0 hd3
        have hs1 : - 4 * (((N G S v).card : ℤ) - (Lo G S 2 v).card) ≤
            ∑ u ∈ N G S v \ Lo G S 2 v, (w u v - w v u) := by
          have : ∑ u ∈ N G S v \ Lo G S 2 v, (-4 : ℤ) ≤
              ∑ u ∈ N G S v \ Lo G S 2 v, (w u v - w v u) := by
            refine sum_le_sum fun u hu => ?_
            obtain ⟨h3, h4⟩ := hdu u hu
            simp only [w, if_neg hd, if_neg h3, hDv, and_false, if_false]
            split_ifs <;> norm_num
          rw [sum_const, nsmul_eq_mul, hcard] at this
          linarith
        rw [hsplit, hs2]
        constructor
        · omega
        · intro h7; omega
      · push_neg at hex
        have hs1 : ∑ u ∈ N G S v \ Lo G S 2 v, (w u v - w v u) = 0 := by
          refine sum_eq_zero fun u hu => ?_
          obtain ⟨h3, h4⟩ := hdu u hu
          simp only [w, if_neg hd, if_neg h3, hDv, hex u (mem_sdiff.1 hu).1, and_false, if_false]
          norm_num
        have h8 : ¬ ((N G S v).card = 3 ∧ (Lo G S 2 v).card = 1) := fun h9 => hDv (Or.inl h9)
        have h9 : ¬ ((N G S v).card = 4 ∧ (Lo G S 2 v).card = 3) := fun h9 => hDv (Or.inr h9)
        rw [hsplit, hs1, hs2]
        constructor
        · omega
        · intro h7; omega
  have key := discharge (G := G) (S := S) 21 60 w (by
    intro v hv
    by_cases hd : (N G S v).card = 2
    · have : ∑ u ∈ N G S v, (w u v - w v u) = ∑ u ∈ N G S v, 9 := by
        refine sum_congr rfl fun u hu => ?_
        simp only [w, if_pos hd, if_neg (not_two_nb h hv hd hu), hd, lt_irrefl, false_and, if_false]
        norm_num
      rw [this, sum_const, hd]; norm_num
    · exact (big v hv hd).1) (by
    have : (7 : ℤ) * ∑ v ∈ S, ((N G S v).card : ℤ) ≤ 20 * S.card := by exact_mod_cast hm
    linarith)
  intro v hv
  by_cases hd : (N G S v).card = 2
  · exact Or.inl hd
  · obtain ⟨h1, h2⟩ := (big v hv hd).2 (key v hv)
    exact Or.inr ⟨h1, fin_of_lo h (by rw [h1, h2])⟩

/-- Seven or more colors. -/
theorem count_seven {S : Finset V} (h : Mini G c S) (hc : 7 ≤ c)
    (hm : (c + 2) * ∑ v ∈ S, (N G S v).card ≤ 4 * c * S.card) : Fin2 G c S := by
  have low : ∀ v ∈ S, (Lo G S 3 v).card = 0 ∨ c + (Lo G S 3 v).card ≤ 2 * (N G S v).card := by
    intro v hv
    rcases (Lo G S 3 v).eq_empty_or_nonempty with h1 | h1
    · exact Or.inl (by simp [h1])
    · exact Or.inr (mini_low h (Or.inr ⟨rfl, hc⟩) hv h1)
  have hC : (7 : ℤ) ≤ c := by exact_mod_cast hc
  let w : V → V → ℤ := fun _ u => if (N G S u).card = 2 then 3 * (c - 2) else
    if (N G S u).card = 3 then (c : ℤ) - 6 else 0
  /- neighbors of vertices of degree at most 3 have degree at least 4 -/
  have small : ∀ v ∈ S, (N G S v).card ≤ 3 → ∀ u ∈ N G S v, w v u = 0 := by
    intro v hv hd u hu
    have h1 : u ∉ Lo G S 3 v := fun h1 => by
      have := card_pos.2 ⟨u, h1⟩
      have := low v hv
      omega
    have h2 : 3 < (N G S u).card := by
      by_contra h3; exact h1 (mem_Lo.2 ⟨mem_N.1 hu, by omega⟩)
    simp only [w, if_neg (show (N G S u).card ≠ 2 by omega), if_neg (show (N G S u).card ≠ 3 by omega)]
  have big : ∀ v ∈ S, 3 < (N G S v).card → 12 * (c : ℤ) ≤ 3 * (c + 2) * ((N G S v).card : ℤ) +
      ∑ u ∈ N G S v, (w u v - w v u) ∧ (3 * (c + 2) * ((N G S v).card : ℤ) +
      ∑ u ∈ N G S v, (w u v - w v u) = 12 * c → (N G S v).card = c ∧ (Lo G S 2 v).card = c) := by
    intro v hv hd
    have hsub : Lo G S 2 v ⊆ Lo G S 3 v := fun u hu => by
      rw [mem_Lo] at hu ⊢; exact ⟨hu.1, by omega⟩
    have hs : ∑ u ∈ N G S v, (w u v - w v u) = - (3 * (c - 2) * (Lo G S 2 v).card +
        (c - 6) * ((Lo G S 3 v).card - (Lo G S 2 v).card)) := by
      have e1 : ∑ u ∈ N G S v, (w u v - w v u) = - ∑ u ∈ N G S v, w v u := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun u _ => ?_
        simp only [w, if_neg (show (N G S v).card ≠ 2 by omega),
          if_neg (show (N G S v).card ≠ 3 by omega)]
        ring
      have e2 : ∑ u ∈ N G S v \ Lo G S 3 v, w v u = 0 := by
        refine sum_eq_zero fun u hu => ?_
        obtain ⟨h3, h4⟩ := mem_sdiff.1 hu
        have h5 : 3 < (N G S u).card := by
          by_contra h6; exact h4 (mem_Lo.2 ⟨mem_N.1 h3, by omega⟩)
        simp only [w, if_neg (show (N G S u).card ≠ 2 by omega),
          if_neg (show (N G S u).card ≠ 3 by omega)]
      have e3 : ∑ u ∈ Lo G S 2 v, w v u = 3 * (c - 2) * (Lo G S 2 v).card := by
        have : ∑ u ∈ Lo G S 2 v, w v u = ∑ u ∈ Lo G S 2 v, 3 * ((c : ℤ) - 2) := by
          refine sum_congr rfl fun u hu => ?_
          simp only [w, if_pos ((Lo_two h (Lo_sub _ _ _ hu)).1 hu)]
        rw [this, sum_const, nsmul_eq_mul]; ring
      have e4 : ∑ u ∈ Lo G S 3 v \ Lo G S 2 v, w v u =
          (c - 6) * ((Lo G S 3 v).card - (Lo G S 2 v).card) := by
        have : ∑ u ∈ Lo G S 3 v \ Lo G S 2 v, w v u =
            ∑ u ∈ Lo G S 3 v \ Lo G S 2 v, ((c : ℤ) - 6) := by
          refine sum_congr rfl fun u hu => ?_
          obtain ⟨h3, h4⟩ := mem_sdiff.1 hu
          have h5 := (mem_Lo.1 h3).2
          have h6 := mini_deg h (mem_Lo.1 h3).1.1
          have h7 : (N G S u).card ≠ 2 := fun h8 => h4 ((Lo_two h (Lo_sub _ _ _ h3)).2 h8)
          simp only [w, if_neg h7, if_pos (show (N G S u).card = 3 by omega)]
        rw [this, sum_const, nsmul_eq_mul, card_sdiff_of_subset hsub,
          Nat.cast_sub (card_le_card hsub)]
        ring
      rw [e1, ← sum_sdiff (Lo_sub S 3 v), e2, ← sum_sdiff hsub, e3, e4]; ring
    rw [hs]
    have a1 := low v hv
    have a2 := card_le_card hsub
    have a3 := card_le_card (Lo_sub (G := G) S 3 v)
    obtain ⟨d, hd'⟩ : ∃ d : ℕ, d = (N G S v).card := ⟨_, rfl⟩
    obtain ⟨n2, hn2⟩ : ∃ d : ℕ, d = (Lo G S 2 v).card := ⟨_, rfl⟩
    obtain ⟨n3, hn3⟩ : ∃ d : ℕ, d = (Lo G S 3 v).card := ⟨_, rfl⟩
    rw [← hd', ← hn3] at a1 a3
    rw [← hn2, ← hn3] at a2
    rw [← hd'] at hd ⊢
    rw [← hn2, ← hn3]
    have b2 : (n2 : ℤ) ≤ n3 := by exact_mod_cast a2
    have b3 : (n3 : ℤ) ≤ d := by exact_mod_cast a3
    have bd : (4 : ℤ) ≤ d := by exact_mod_cast hd
    have b4 : 0 ≤ 2 * (c : ℤ) * (n3 - n2) := mul_nonneg (by linarith) (by linarith)
    rcases a1 with a1 | a1
    · have : (n3 : ℤ) = 0 := by exact_mod_cast a1
      rw [this] at b2 b4 ⊢
      have b5 : (n2 : ℤ) = 0 := le_antisymm b2 (by positivity)
      rw [b5]
      have : 3 * ((c : ℤ) + 2) * 4 ≤ 3 * (c + 2) * d := mul_le_mul_of_nonneg_left bd (by linarith)
      constructor
      · linarith
      · intro h9; linarith
    · have b1 : (c : ℤ) + n3 ≤ 2 * d := by exact_mod_cast a1
      have b6 : (0 : ℤ) ≤ 3 * (c - 2) := by linarith
      by_cases hcd : c ≤ d
      · have b7 : (c : ℤ) ≤ d := by exact_mod_cast hcd
        have b8 := mul_le_mul_of_nonneg_left b3 b6
        constructor
        · linarith
        · intro h9
          have c1 : (d : ℤ) = c := by linarith
          have c2 : 2 * (c : ℤ) * (n3 - n2) = 0 := by linarith
          have c3 : (n3 : ℤ) - n2 = 0 := by
            rcases mul_eq_zero.1 c2 with h | h
            · linarith
            · exact h
          have c4 : 3 * ((c : ℤ) - 2) * (d - n3) = 0 := by linarith
          have c5 : (d : ℤ) - n3 = 0 := by
            rcases mul_eq_zero.1 c4 with h | h
            · linarith
            · exact h
          constructor
          · exact_mod_cast c1
          · have : (n2 : ℤ) = c := by linarith
            exact_mod_cast this
      · have b7 : (d : ℤ) + 1 ≤ c := by exact_mod_cast Nat.lt_of_not_le hcd
        have b8 := mul_le_mul_of_nonneg_left (show (n3 : ℤ) ≤ 2 * d - c by linarith) b6
        have b9 : 0 < 3 * ((c : ℤ) - 6) * (c - d) := mul_pos (by linarith) (by linarith)
        constructor
        · linarith
        · intro h9; linarith
  have key := discharge (G := G) (S := S) (3 * (c + 2)) (12 * c) w (by
    intro v hv
    have h2 := mini_deg h hv
    by_cases hd : 3 < (N G S v).card
    · exact (big v hv hd).1
    · have e1 : ∑ u ∈ N G S v, (w u v - w v u) = ∑ u ∈ N G S v, w v v :=
        sum_congr rfl fun u hu => by rw [small v hv (by omega) u hu, sub_zero]
      rw [e1, sum_const, nsmul_eq_mul]
      rcases (show (N G S v).card = 2 ∨ (N G S v).card = 3 by omega) with h3 | h3
      · simp only [w, h3, if_true]; push_cast; linarith
      · simp only [w, h3, if_true]; norm_num; linarith) (by
    have : ((c : ℤ) + 2) * ∑ v ∈ S, ((N G S v).card : ℤ) ≤ 4 * c * S.card := by exact_mod_cast hm
    linarith)
  intro v hv
  by_cases hd : (N G S v).card = 2
  · exact Or.inl hd
  by_cases hd3 : 3 < (N G S v).card
  · obtain ⟨h1, h2⟩ := (big v hv hd3).2 (key v hv)
    exact Or.inr ⟨h1, fin_of_lo h (by rw [h1, h2])⟩
  · /- a vertex of degree three would have neighbors of degree two -/
    exfalso
    have h2 := mini_deg h hv
    obtain ⟨u, hu⟩ := card_pos.1 (show 0 < (N G S v).card by omega)
    have hu1 := mem_N.1 hu
    have h3 : 3 < (N G S u).card := by
      by_contra h3
      have h4 : u ∈ Lo G S 3 v := mem_Lo.2 ⟨hu1, by omega⟩
      have := card_pos.2 ⟨u, h4⟩
      have := low v hv
      omega
    obtain ⟨h5, h6⟩ := (big u hu1.1 h3).2 (key u hu1.1)
    exact hd (fin_of_lo h (by rw [h5, h6]) v (mem_N.2 ⟨hv, hu1.2.symm⟩))

/-! ### The final structure and the theorems -/

/-- Two vertices of `B` joined through a vertex of degree 2. -/
def Hg (G : SimpleGraph V) [DecidableRel G.Adj] (S B : Finset V) : SimpleGraph V where
  Adj p q := p ≠ q ∧ p ∈ B ∧ q ∈ B ∧ ∃ u ∈ S, (N G S u).card = 2 ∧ G.Adj u p ∧ G.Adj u q
  symm := ⟨fun _ _ ⟨h1, h2, h3, u, h4, h5, h6, h7⟩ => ⟨h1.symm, h3, h2, u, h4, h5, h7, h6⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem pair_N {S : Finset V} {u p q : V} (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    (hu : (N G S u).card = 2) (h1 : G.Adj u p) (h2 : G.Adj u q) : N G S u = {p, q} := by
  symm
  refine eq_of_subset_of_card_le ?_ ?_
  · intro w hw
    rcases mem_insert.1 hw with rfl | hw
    · exact mem_N.2 ⟨hp, h1⟩
    · rw [mem_singleton.1 hw]; exact mem_N.2 ⟨hq, h2⟩
  · rw [hu, card_pair hpq]

theorem no_mini {S : Finset V} (h : Mini G c S) (hF : Fin2 G c S) : False := by
  classical
  have hc := h.1
  obtain ⟨B, hB⟩ : ∃ B, B = S.filter fun v => (N G S v).card ≠ 2 := ⟨_, rfl⟩
  have hBm : ∀ v, v ∈ B ↔ v ∈ S ∧ (N G S v).card ≠ 2 := fun v => by rw [hB, mem_filter]
  have hBS : B ⊆ S := fun v hv => ((hBm v).1 hv).1
  have hBc : ∀ v ∈ B, (N G S v).card = c ∧ ∀ u ∈ N G S v, (N G S u).card = 2 := fun v hv =>
    (hF v (hBS hv)).resolve_left ((hBm v).1 hv).2
  have hBi : ∀ v ∈ B, ∀ u ∈ B, ¬ G.Adj v u := fun v hv u hu huv =>
    ((hBm u).1 hu).2 ((hBc v hv).2 u (mem_N.2 ⟨hBS hu, huv⟩))
  haveI : DecidableRel (Hg G S B).Adj := Classical.decRel _
  obtain ⟨f, hf⟩ := brooks (H := Hg G S B) (c := c) (by omega) _ B rfl (by
    intro p hp
    have hch : ∀ q, ∃ u, q ∈ N (Hg G S B) B p →
        u ∈ S ∧ (N G S u).card = 2 ∧ G.Adj u p ∧ G.Adj u q := by
      intro q
      by_cases hq : q ∈ N (Hg G S B) B p
      · obtain ⟨-, -, -, -, u, h1, h2, h3, h4⟩ := mem_N.1 hq
        exact ⟨u, fun _ => ⟨h1, h2, h3, h4⟩⟩
      · exact ⟨p, fun h => absurd h hq⟩
    choose g hg using hch
    rw [← (hBc p hp).1]
    refine card_le_card_of_injOn g (fun q hq => ?_) fun q hq q' hq' e => ?_
    · have := hg q hq
      exact mem_N.2 ⟨this.1, this.2.2.1.symm⟩
    · have a1 := hg q hq
      have a2 := hg q' hq'
      have b1 := mem_N.1 (show q ∈ N (Hg G S B) B p from hq)
      have b2 := mem_N.1 (show q' ∈ N (Hg G S B) B p from hq')
      have c1 := pair_N (hBS hp) (hBS b1.1) b1.2.1 a1.2.1 (a1.2.2).1 (a1.2.2).2
      have c2 := mem_N.2 ⟨hBS b2.1, (a2.2.2).2⟩
      rw [← e, c1] at c2
      rcases mem_insert.1 c2 with h1 | h1
      · exact absurd h1.symm b2.2.1
      · exact (mem_singleton.1 h1).symm) (by
    intro K hK hcl
    by_contra hlt
    push_neg at hlt
    obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (c + 1)) (β := K)
      (by rw [Fintype.card_fin, Fintype.card_coe]; exact hlt)
    have hinj : Function.Injective fun i => (b i : V) := fun i j e => b.injective (Subtype.ext e)
    have hch : ∀ i j, ∃ u, i ≠ j → u ∈ S ∧ (N G S u).card = 2 ∧ G.Adj u (b i) ∧ G.Adj u (b j) := by
      intro i j
      by_cases hij : i = j
      · exact ⟨b i, fun h => absurd hij h⟩
      · obtain ⟨-, -, -, u, h1⟩ := hcl _ (b i).2 _ (b j).2 fun e => hij (hinj e)
        exact ⟨u, fun _ => h1⟩
    choose s hs using hch
    exact h.2.1 ⟨fun i => b i, s, hinj, fun i => hBS (hK (b i).2),
      fun i j => hBi _ (hK (b i).2) _ (hK (b j).2), hs⟩)
  have hNB : ∀ w ∈ B, N G B w = ∅ := by
    intro w hw
    rw [← not_nonempty_iff_eq_empty]
    rintro ⟨u, hu⟩
    exact hBi w hw u (mem_N.1 hu).1 (mem_N.1 hu).2
  have hSB : B ∪ S \ B = S := union_sdiff_of_subset hBS
  have hLm : ∀ l ∈ S \ B, l ∈ S ∧ (N G S l).card = 2 := by
    intro l hl
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hl
    refine ⟨h1, ?_⟩
    by_contra h3; exact h2 ((hBm l).2 ⟨h1, h3⟩)
  obtain ⟨f', k1, k2, k3⟩ := fill (G := G) (f := f)
    (fun u hu v hv huv => absurd huv (hBi u hu v hv)) (S \ B) disjoint_sdiff (by
      intro l hl
      rw [hSB, (hLm l hl).2]
      have e1 : ∑ w ∈ N G B l, ga G f B w ≤ ∑ w ∈ N G B l, 1 :=
        sum_le_sum fun w hw => ga_small (by rw [hNB w (mem_N.1 hw).1]; simp)
      rw [sum_const, smul_eq_mul, mul_one] at e1
      have e2 := card_le_card (N_mono (G := G) hBS l)
      rw [(hLm l hl).2] at e2
      omega)
  rw [hSB] at k2 k3
  refine mini_done h f' k2 fun v hv _ => ?_
  by_cases hvB : v ∈ B
  · refine k3 v hvB (Or.inr ?_)
    obtain ⟨u, hu⟩ := card_pos.1 (show 0 < (N G S v).card by rw [(hBc v hvB).1]; omega)
    have hu1 := mem_N.1 hu
    exact ⟨u, mem_N.2 ⟨mem_sdiff.2 ⟨hu1.1, fun h1 => hBi v hvB u h1 hu1.2⟩, hu1.2⟩⟩
  · have hd := (hLm v (mem_sdiff.2 ⟨hv, hvB⟩)).2
    have hBn : ∀ u ∈ N G S v, u ∈ B := by
      intro u hu
      have hu1 := mem_N.1 hu
      exact (hBm u).2 ⟨hu1.1, fun h1 => mini_indep h hv hu1.1 hu1.2 hd h1⟩
    obtain ⟨p, q, hpq, e⟩ := card_eq_two.1 hd
    have hp : p ∈ N G S v := by rw [e]; simp
    have hq : q ∈ N G S v := by rw [e]; simp
    refine uni_of_two (by omega) hp hq ?_
    rw [k1 p (hBn p hp), k1 q (hBn q hq)]
    exact hf p (hBn p hp) q (hBn q hq)
      ⟨hpq, hBn p hp, hBn q hq, v, hv, hd, (mem_N.1 hp).2, (mem_N.1 hq).2⟩

/-- Theorem 1.3 for vertex sets. -/
theorem col_of (hc : 5 ≤ c)
    (hm : ∀ S : Finset V, (c + 2) * ∑ v ∈ S, (N G S v).card ≤ 4 * c * S.card) (k : ℕ) :
    ∀ S : Finset V, S.card = k → ¬ Bad G c S → Col G c S := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro S hk hB
  by_contra hcon
  have h : Mini G c S := ⟨hc, hB, hcon, fun T hT hBT =>
    ih T.card (by rw [← hk]; exact card_lt_card hT) T rfl hBT⟩
  rcases (show c = 5 ∨ c = 6 ∨ 7 ≤ c by omega) with h1 | h1 | h1
  · exact no_mini h (count_five h h1 (hm S))
  · exact no_mini h (count_six h h1 (hm S))
  · exact no_mini h (count_seven h h1 (hm S))

theorem avg_eq (S : Finset V) :
    avgDegOn G S = ((∑ v ∈ S, (N G S v).card : ℕ) : ℚ) / S.card := by
  have : ((S ×ˢ S).filter fun p => G.Adj p.1 p.2).card = ∑ v ∈ S, (N G S v).card := by
    rw [card_filter, sum_product]
    refine sum_congr rfl fun v _ => ?_
    rw [N, card_filter]
  rw [avgDegOn, this]

theorem mad_nat (h : MadLe G (4 * (c : ℚ) / ((c : ℚ) + 2))) (S : Finset V) :
    (c + 2) * ∑ v ∈ S, (N G S v).card ≤ 4 * c * S.card := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have h1 := h S hS
  have h2 : (0 : ℚ) < S.card := by exact_mod_cast card_pos.2 hS
  rw [avg_eq, div_le_div_iff₀ h2 (by positivity)] at h1
  have h3 : ((c : ℚ) + 2) * ((∑ v ∈ S, (N G S v).card : ℕ) : ℚ) ≤ 4 * c * S.card := by linarith
  exact_mod_cast h3

theorem N_univ (v : V) : N G univ v = univ.filter fun u => G.Adj v u := rfl

/-- The edge vertex of two branch vertices. -/
def ed {n : ℕ} (i j : Fin n) (h : i ≠ j) : {e : Sym2 (Fin n) // ¬ e.IsDiag} :=
  ⟨s(i, j), by simpa using h⟩

theorem sub_adj {n : ℕ} (i : Fin n) (e : {e : Sym2 (Fin n) // ¬ e.IsDiag}) :
    (subdividedK n).Adj (Sum.inl i) (Sum.inr e) ↔ i ∈ e.1 := by
  rw [subdividedK, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨i', e', h1, h2, h3⟩ | ⟨i', e', h1, h2, h3⟩⟩
    · cases h1; cases h2; exact h3
    · cases h1
  · exact fun h => ⟨by simp, Or.inl ⟨i, e, rfl, rfl, h⟩⟩

theorem sub_ll {n : ℕ} (i j : Fin n) : ¬ (subdividedK n).Adj (Sum.inl i) (Sum.inl j) := by
  simp [subdividedK, SimpleGraph.fromRel_adj]

theorem sub_rr {n : ℕ} (e e' : {e : Sym2 (Fin n) // ¬ e.IsDiag}) :
    ¬ (subdividedK n).Adj (Sum.inr e) (Sum.inr e') := by
  simp [subdividedK, SimpleGraph.fromRel_adj]

theorem class_of_bad (h : Bad G c (univ : Finset V)) : InClass G c := by
  obtain ⟨b, s, hs⟩ := h
  have hex : ∀ e : {e : Sym2 (Fin (c + 1)) // ¬ e.IsDiag}, ∃ u : V, (N G univ u).card = 2 ∧
      ∀ v, G.Adj u v ↔ ∃ i ∈ e.1, v = b i := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ i j =>
    have hij : i ≠ j := by simpa using he
    refine ⟨s i j, (hs.2.2.2 i j hij).2.1, fun v => ?_⟩
    have h1 := str_N hs hij
    have h2 : v ∈ N G univ (s i j) ↔ v = b i ∨ v = b j := by rw [h1]; simp
    rw [mem_N] at h2
    simpa using h2
  choose g hg1 hg2 using hex
  have hne : ∀ e k, g e ≠ b k := by
    rintro ⟨e, he⟩ k h1
    induction e using Sym2.ind with
    | _ i j =>
    have := (hg2 ⟨s(i, j), he⟩ (b i)).2 ⟨i, by simp, rfl⟩
    rw [h1] at this
    exact hs.2.2.1 _ _ this
  let F : Fin (c + 1) ⊕ {e : Sym2 (Fin (c + 1)) // ¬ e.IsDiag} → V := Sum.elim b g
  have hF : Function.Injective F := by
    rintro (i | e) (j | e') h1
    · exact congrArg _ (hs.1 h1)
    · exact absurd h1.symm (hne e' i)
    · exact absurd h1 (hne e j)
    · have h1 : g e = g e' := h1
      refine congrArg _ (Subtype.ext (Sym2.ext fun k => ?_))
      have h2 := hg2 e (b k)
      rw [h1, hg2 e' (b k)] at h2
      constructor
      · intro h3
        obtain ⟨i, h4, h5⟩ := h2.2 ⟨k, h3, rfl⟩
        rw [hs.1 h5]; exact h4
      · intro h3
        obtain ⟨i, h4, h5⟩ := h2.1 ⟨k, h3, rfl⟩
        rw [hs.1 h5]; exact h4
  have key : ∀ i e, G.Adj (b i) (g e) ↔ i ∈ e.1 := by
    intro i e
    rw [G.adj_comm, hg2]
    exact ⟨fun ⟨j, h1, h2⟩ => by rw [hs.1 h2]; exact h1, fun h1 => ⟨i, h1, rfl⟩⟩
  refine ⟨⟨⟨F, hF⟩, ?_⟩, fun e => ?_⟩
  · rintro (i | e) (j | e')
    · exact iff_of_false (hs.2.2.1 i j) (sub_ll i j)
    · exact (key i e').trans (sub_adj i e').symm
    · rw [SimpleGraph.adj_comm (subdividedK (c + 1)), sub_adj]
      exact (G.adj_comm _ _).trans (key j e)
    · refine iff_of_false (fun h1 => ?_) (sub_rr e e')
      obtain ⟨i, -, h2⟩ := (hg2 e _).1 h1
      exact hne e' i h2
  · show G.degree (g e) = 2
    rw [← hg1 e, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext u; simp [mem_N]

theorem cf_of_col {S : Finset V} (h : Col G c (univ : Finset V)) :
    ∃ f : V → Fin c, IsConflictFree G c f := by
  obtain ⟨f, h1, h2⟩ := h
  refine ⟨f, fun u v => h1 u (mem_univ _) v (mem_univ _), fun v ⟨u, hu⟩ => ?_⟩
  obtain ⟨p, hp, h3⟩ := h2 v (mem_univ _) (by simp) ⟨u, mem_N.2 ⟨mem_univ _, hu⟩⟩
  refine ⟨f p, card_eq_one.2 ⟨p, ?_⟩⟩
  ext w
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · exact fun ⟨h4, h5⟩ => h3 w (mem_N.2 ⟨mem_univ _, h4⟩) h5
  · rintro rfl; exact ⟨(mem_N.1 hp).2, rfl⟩

theorem odd_of_cf {f : V → Fin c} (h : IsConflictFree G c f) : IsOddColoring G c f :=
  ⟨h.1, fun v hv => by obtain ⟨a, ha⟩ := h.2 v hv; exact ⟨a, by rw [ha]; exact odd_one⟩⟩

/-- Neighbors of a subdivision vertex. -/
theorem class_N (φ : subdividedK (c + 1) ↪g G) (hφ : ∀ e, G.degree (φ (Sum.inr e)) = 2)
    {i j : Fin (c + 1)} (hij : i ≠ j) :
    G.neighborFinset (φ (Sum.inr (ed i j hij))) = {φ (Sum.inl i), φ (Sum.inl j)} := by
  have h1 : ∀ k, k = i ∨ k = j → G.Adj (φ (Sum.inr (ed i j hij))) (φ (Sum.inl k)) := by
    intro k hk
    rw [SimpleGraph.Embedding.map_adj_iff, SimpleGraph.adj_comm, sub_adj]
    simpa [ed] using hk
  symm
  refine eq_of_subset_of_card_le ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset]
    rcases mem_insert.1 hw with rfl | hw
    · exact h1 i (Or.inl rfl)
    · rw [mem_singleton.1 hw]; exact h1 j (Or.inr rfl)
  · rw [SimpleGraph.card_neighborFinset_eq_degree, hφ, card_pair]
    exact fun h => hij (Sum.inl_injective (φ.injective h))

theorem not_odd (h : InClass G c) (f : V → Fin c) (hf : IsOddColoring G c f) : False := by
  obtain ⟨φ, hφ⟩ := h
  have hinj : Function.Injective fun i => f (φ (Sum.inl i)) := by
    intro i j e
    by_contra hij
    have e : f (φ (Sum.inl i)) = f (φ (Sum.inl j)) := e
    have hN := class_N φ hφ hij
    have hne : φ (Sum.inl i) ≠ φ (Sum.inl j) := fun h => hij (Sum.inl_injective (φ.injective h))
    obtain ⟨a, ha⟩ := hf.2 (φ (Sum.inr (ed i j hij))) ⟨φ (Sum.inl i), by
      rw [← SimpleGraph.mem_neighborFinset, hN]; simp⟩
    have h1 : (univ.filter fun u => G.Adj (φ (Sum.inr (ed i j hij))) u ∧ f u = a) =
        ({φ (Sum.inl i), φ (Sum.inl j)} : Finset V).filter fun u => f u = a := by
      rw [← hN]; ext u; simp
    rw [h1] at ha
    by_cases h2 : f (φ (Sum.inl i)) = a
    · rw [filter_true_of_mem, card_pair hne] at ha
      · exact absurd ha (by decide)
      · intro u hu
        rcases mem_insert.1 hu with rfl | hu
        · exact h2
        · rw [mem_singleton.1 hu, ← e]; exact h2
    · rw [filter_false_of_mem, card_empty] at ha
      · exact absurd ha (by decide)
      · intro u hu
        rcases mem_insert.1 hu with rfl | hu
        · exact h2
        · rw [mem_singleton.1 hu, ← e]; exact h2
  have := Fintype.card_le_of_injective _ hinj
  simp at this

/-- A graph of the class has a subgraph of average degree `4c/(c+2)`. -/
theorem class_dense (h : InClass G c) : ∃ S : Finset V, S.Nonempty ∧
    4 * c * S.card ≤ (c + 2) * ∑ v ∈ S, (N G S v).card := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨univ.map φ.toEmbedding, by simp, ?_⟩
  rw [card_map, sum_map, card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.sum_sum_type,
    Sym2.card_subtype_not_diag, Fintype.card_fin]
  have h1 : ∀ i : Fin (c + 1), c ≤ (N G (univ.map φ.toEmbedding) (φ (Sum.inl i))).card := by
    intro i
    have e : ((univ.erase i).attach.image fun j =>
        φ (Sum.inr (ed i j.1 (ne_of_mem_erase j.2).symm))).card = c := by
      rw [card_image_of_injective, card_attach, card_erase_of_mem (mem_univ _), card_univ,
        Fintype.card_fin]
      · rfl
      · intro j j' e
        have h2 := congrArg Subtype.val (Sum.inr_injective (φ.injective e))
        simp only [ed] at h2
        exact Subtype.ext (Sym2.congr_right.1 h2)
    calc c = _ := e.symm
      _ ≤ _ := card_le_card fun u hu => by
        obtain ⟨j, -, rfl⟩ := mem_image.1 hu
        refine mem_N.2 ⟨mem_map_of_mem _ (mem_univ _), ?_⟩
        rw [SimpleGraph.Embedding.map_adj_iff, sub_adj]
        simp [ed]
  have h2 : ∀ e, 2 ≤ (N G (univ.map φ.toEmbedding) (φ (Sum.inr e))).card := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ i j =>
    have hij : i ≠ j := by simpa using he
    have h3 := class_N φ hφ hij
    have hne : φ (Sum.inl i) ≠ φ (Sum.inl j) := fun h => hij (Sum.inl_injective (φ.injective h))
    rw [← card_pair hne, ← h3]
    refine card_le_card fun u hu => ?_
    have h4 := (SimpleGraph.mem_neighborFinset _ _ _).1 hu
    rw [h3] at hu
    refine mem_N.2 ⟨?_, h4⟩
    rcases mem_insert.1 hu with rfl | hu
    · exact mem_map_of_mem _ (mem_univ _)
    · rw [mem_singleton.1 hu]; exact mem_map_of_mem _ (mem_univ _)
  have h3 : (c + 1) * c ≤ ∑ i : Fin (c + 1), (N G (univ.map φ.toEmbedding) (φ (Sum.inl i))).card := by
    have := sum_le_sum fun (i : Fin (c + 1)) (_ : i ∈ univ) => h1 i
    simpa using this
  have h4 : (c + 1).choose 2 * 2 ≤ ∑ e : {e : Sym2 (Fin (c + 1)) // ¬ e.IsDiag},
      (N G (univ.map φ.toEmbedding) (φ (Sum.inr e))).card := by
    have := sum_le_sum fun (e : {e : Sym2 (Fin (c + 1)) // ¬ e.IsDiag}) (_ : e ∈ univ) => h2 e
    rw [sum_const, card_univ, Sym2.card_subtype_not_diag, Fintype.card_fin] at this
    simpa using this
  have h5 : (c + 1).choose 2 * 2 = (c + 1) * c := by
    have := Nat.triangle_succ c
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    exact Nat.div_mul_cancel (by rw [mul_comm]; exact (Nat.even_mul_succ_self c).two_dvd)
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left (c + 2) (Nat.add_le_add h3 h4))
  rw [h5]
  have : 4 * c * ((c + 1).choose 2) = 2 * c * ((c + 1).choose 2 * 2) := by ring
  rw [mul_add, this, h5]; ring

theorem final (hc : 5 ≤ c) :
    (MadLe G (4 * (c : ℚ) / ((c : ℚ) + 2)) →
      ((¬ ∃ f : V → Fin c, IsConflictFree G c f) ↔ InClass G c) ∧
      ((¬ ∃ f : V → Fin c, IsOddColoring G c f) ↔ InClass G c)) ∧
    (MadLt G (4 * (c : ℚ) / ((c : ℚ) + 2)) → ∃ f : V → Fin c, IsConflictFree G c f) := by
  have col1 : MadLe G (4 * (c : ℚ) / ((c : ℚ) + 2)) → ¬ InClass G c →
      ∃ f : V → Fin c, IsConflictFree G c f := fun h1 h2 =>
    cf_of_col (S := univ) (col_of hc (mad_nat h1) _ univ rfl fun h3 => h2 (class_of_bad h3))
  refine ⟨fun h => ⟨⟨fun h1 => ?_, fun h1 ⟨f, hf⟩ => not_odd h1 f (odd_of_cf hf)⟩,
    ⟨fun h1 => ?_, fun h1 ⟨f, hf⟩ => not_odd h1 f hf⟩⟩, fun h => ?_⟩
  · by_contra h2; exact h1 (col1 h h2)
  · by_contra h2
    obtain ⟨f, hf⟩ := col1 h h2
    exact h1 ⟨f, odd_of_cf hf⟩
  · refine col1 (fun S hS => (h S hS).le) fun h2 => ?_
    obtain ⟨S, hS, h3⟩ := class_dense h2
    have h1 := h S hS
    have h4 : (0 : ℚ) < S.card := by exact_mod_cast card_pos.2 hS
    rw [avg_eq, div_lt_div_iff₀ h4 (by positivity)] at h1
    have h5 : 4 * (c : ℚ) * S.card ≤ (c + 2) * ((∑ v ∈ S, (N G S v).card : ℕ) : ℚ) := by
      exact_mod_cast h3
    linarith
end OMA.PCF

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_06563_c2.main := by
  intro c hc V _ _ G _
  exact OMA.PCF.final hc
