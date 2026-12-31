import OMAReductions.R_opg_jorgensens_conjecture_R1_H2_R1

-- Step opg-jorgensens-conjecture.R1.H2.R1.H1: hypothesis H1 of reduction opg-jorgensens-conjecture.R1.H2.R1
-- Credit: @PythonProgrammer77
-- Proof that every 6-connected graph G on 10 vertices contains a K_6 minor (hence H1 holds vacuously).
-- Let H = G^c on Fin 10 (Delta(H) <= 3); extend H to an edge-maximal subcubic graph on Fin 10.
-- Four structural cases construct a (2 singletons + 4 disjoint edges) K_6 minor in H^c:
--   1. Some non-edge u, v in H has >= 2 common neighbors: Hall matching on K_{4,4} \ H + 4-swap K_{2,2} elimination.
--   2. H contains a K_4 (isolated component): pair K_4 with 4 vertices outside an edge of G in V \ K_4.
--   3. H is K_{2,2}-free and has non-adjacent u, v with disjoint neighborhoods: Hall matching on K_{4,4} \ H.
--   4. H is K_{2,2}-free with diameter <= 2 (hence 3-regular): pair unique common neighbor w with y, plus Hall on K_{3,3} \ H.

namespace OMA.P_opg_jorgensens_conjecture_R1_H2_R1_H1

open OMA.S_opg_jorgensens_conjecture OMA.R_opg_jorgensens_conjecture_R1
  OMA.R_opg_jorgensens_conjecture_R1_H2_R1 SimpleGraph Finset Function

/-! ### Basic K_6 minor transport and monotonicity -/

private lemma reachable_mono {V : Type*} {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    {S : Set V} {x y : S} (h : (G₁.induce S).Reachable x y) :
    (G₂.induce S).Reachable x y := by
  obtain ⟨p⟩ := h
  let f : (G₁.induce S) →g (G₂.induce S) := ⟨id, fun hab => hle hab⟩
  exact ⟨p.map f⟩

private lemma hasK6Minor_mono {V : Type*} {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (h : HasK6Minor G₁) : HasK6Minor G₂ := by
  obtain ⟨B, hne, hdisj, hconn, htouch⟩ := h
  refine ⟨B, hne, hdisj, fun i => ?_, fun i j hij => ?_⟩
  · exact { preconnected := fun x y => reachable_mono hle ((hconn i).preconnected x y),
            nonempty := (hconn i).nonempty }
  · obtain ⟨x, hx, y, hy, hadj⟩ := htouch i j hij
    exact ⟨x, hx, y, hy, hle hadj⟩

private lemma reachable_comap {V W : Type*} (G : SimpleGraph V) (e : W ≃ V)
    {S : Set W} {x y : S} (h : ((G.comap e).induce S).Reachable x y) :
    (G.induce (e '' S)).Reachable ⟨e x.1, Set.mem_image_of_mem e x.2⟩
      ⟨e y.1, Set.mem_image_of_mem e y.2⟩ := by
  obtain ⟨p⟩ := h
  let f : ((G.comap e).induce S) →g (G.induce (e '' S)) :=
    ⟨fun z => ⟨e z.1, Set.mem_image_of_mem e z.2⟩, fun hab => hab⟩
  exact ⟨p.map f⟩

private lemma hasK6Minor_of_comap {V W : Type*} (G : SimpleGraph V) (e : W ≃ V)
    (h : HasK6Minor (G.comap e)) : HasK6Minor G := by
  obtain ⟨B, hne, hdisj, hconn, htouch⟩ := h
  refine ⟨fun i => e '' B i, fun i => (hne i).image e,
    fun i j hij => (Set.disjoint_image_iff e.injective).2 (hdisj i j hij),
    fun i => ?_, fun i j hij => ?_⟩
  · refine { preconnected := fun x y => ?_, nonempty := ?_ }
    · obtain ⟨x₀, hx₀, hx_eq⟩ := x.2
      obtain ⟨y₀, hy₀, hy_eq⟩ := y.2
      have hx' : x = ⟨e x₀, Set.mem_image_of_mem e hx₀⟩ := Subtype.ext hx_eq.symm
      have hy' : y = ⟨e y₀, Set.mem_image_of_mem e hy₀⟩ := Subtype.ext hy_eq.symm
      rw [hx', hy']
      exact reachable_comap G e ((hconn i).preconnected ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩)
    · obtain ⟨x₀, hx₀⟩ := hne i
      exact ⟨⟨e x₀, Set.mem_image_of_mem e hx₀⟩⟩
  · obtain ⟨x, hx, y, hy, hadj⟩ := htouch i j hij
    exact ⟨e x, Set.mem_image_of_mem e hx, e y, Set.mem_image_of_mem e hy, hadj⟩

/-! ### The (2 singletons + 4 pairs) K_6 minor pattern -/

private lemma idx24_disjoint : ∀ i j : Fin 6, i ≠ j →
    Disjoint ((![{0}, {1}, {2, 6}, {3, 7}, {4, 8}, {5, 9}] : Fin 6 → Finset (Fin 10)) i)
      ((![{0}, {1}, {2, 6}, {3, 7}, {4, 8}, {5, 9}] : Fin 6 → Finset (Fin 10)) j) := by
  decide

private lemma pat24 (H : SimpleGraph (Fin 10))
    (u v : Fin 10) (a b : Fin 4 → Fin 10)
    (hinj : Injective ![u, v, a 0, a 1, a 2, a 3, b 0, b 1, b 2, b 3])
    (huv : ¬ H.Adj u v)
    (hab : ∀ i : Fin 4, ¬ H.Adj (a i) (b i))
    (hu : ∀ i : Fin 4, ¬ H.Adj u (a i) ∨ ¬ H.Adj u (b i))
    (hv : ∀ i : Fin 4, ¬ H.Adj v (a i) ∨ ¬ H.Adj v (b i))
    (hcross : ∀ i j : Fin 4, i ≠ j →
      ¬ H.Adj (a i) (a j) ∨ ¬ H.Adj (a i) (b j) ∨
      ¬ H.Adj (b i) (a j) ∨ ¬ H.Adj (b i) (b j)) :
    HasK6Minor Hᶜ := by
  let x : Fin 10 → Fin 10 := ![u, v, a 0, a 1, a 2, a 3, b 0, b 1, b 2, b 3]
  let idx : Fin 6 → Finset (Fin 10) := ![{0}, {1}, {2, 6}, {3, 7}, {4, 8}, {5, 9}]
  let B : Fin 6 → Set (Fin 10) := fun i => x '' (idx i : Set (Fin 10))
  have hadjC : ∀ {p q : Fin 10}, p ≠ q → ¬ H.Adj (x p) (x q) → Hᶜ.Adj (x p) (x q) :=
    fun hpq hnot => ⟨hinj.ne hpq, hnot⟩
  have hmem : ∀ (i : Fin 6) (k : Fin 10), k ∈ idx i → x k ∈ B i :=
    fun i k hk => Set.mem_image_of_mem x (Finset.mem_coe.2 hk)
  have htouch_mk : ∀ (i j : Fin 6) (p q : Fin 10), p ∈ idx i → q ∈ idx j →
      p ≠ q → ¬ H.Adj (x p) (x q) → ∃ r ∈ B i, ∃ s ∈ B j, Hᶜ.Adj r s :=
    fun i j p q hp hq hpq hnot => ⟨x p, hmem i p hp, x q, hmem j q hq, hadjC hpq hnot⟩
  have hpair_u : ∀ (j : Fin 4) (j6 : Fin 6) (pa pb : Fin 10),
      pa ∈ idx j6 → pb ∈ idx j6 → x pa = a j → x pb = b j →
      pa ≠ 0 → pb ≠ 0 → ∃ r ∈ B 0, ∃ s ∈ B j6, Hᶜ.Adj r s := by
    intro j j6 pa pb hpa hpb hxa hxb hpa0 hpb0
    rcases hu j with h | h
    · exact htouch_mk 0 j6 0 pa (by decide) hpa hpa0.symm (by simpa [x, hxa] using h)
    · exact htouch_mk 0 j6 0 pb (by decide) hpb hpb0.symm (by simpa [x, hxb] using h)
  have hpair_v : ∀ (j : Fin 4) (j6 : Fin 6) (pa pb : Fin 10),
      pa ∈ idx j6 → pb ∈ idx j6 → x pa = a j → x pb = b j →
      pa ≠ 1 → pb ≠ 1 → ∃ r ∈ B 1, ∃ s ∈ B j6, Hᶜ.Adj r s := by
    intro j j6 pa pb hpa hpb hxa hxb hpa1 hpb1
    rcases hv j with h | h
    · exact htouch_mk 1 j6 1 pa (by decide) hpa hpa1.symm (by simpa [x, hxa] using h)
    · exact htouch_mk 1 j6 1 pb (by decide) hpb hpb1.symm (by simpa [x, hxb] using h)
  have hpair_cc : ∀ (i j : Fin 4) (i6 j6 : Fin 6) (pai pbi paj pbj : Fin 10),
      i ≠ j → pai ∈ idx i6 → pbi ∈ idx i6 → paj ∈ idx j6 → pbj ∈ idx j6 →
      x pai = a i → x pbi = b i → x paj = a j → x pbj = b j →
      pai ≠ paj → pai ≠ pbj → pbi ≠ paj → pbi ≠ pbj →
      ∃ r ∈ B i6, ∃ s ∈ B j6, Hᶜ.Adj r s := by
    intro i j i6 j6 pai pbi paj pbj hij hpai hpbi hpaj hpbj hxai hxbi hxaj hxbj h1 h2 h3 h4
    rcases hcross i j hij with h | h | h | h
    · exact htouch_mk i6 j6 pai paj hpai hpaj h1 (by simpa [hxai, hxaj] using h)
    · exact htouch_mk i6 j6 pai pbj hpai hpbj h2 (by simpa [hxai, hxbj] using h)
    · exact htouch_mk i6 j6 pbi paj hpbi hpaj h3 (by simpa [hxbi, hxaj] using h)
    · exact htouch_mk i6 j6 pbi pbj hpbi hpbj h4 (by simpa [hxbi, hxbj] using h)
  have Tsymm : ∀ {i j : Fin 6}, (∃ r ∈ B i, ∃ s ∈ B j, Hᶜ.Adj r s) →
      ∃ r ∈ B j, ∃ s ∈ B i, Hᶜ.Adj r s :=
    fun ⟨r, hr, s, hs, h⟩ => ⟨s, hs, r, hr, h.symm⟩
  have T01 : ∃ r ∈ B 0, ∃ s ∈ B 1, Hᶜ.Adj r s :=
    htouch_mk 0 1 0 1 (by decide) (by decide) (by decide) huv
  have T02 := hpair_u 0 2 2 6 (by decide) (by decide) rfl rfl (by decide) (by decide)
  have T03 := hpair_u 1 3 3 7 (by decide) (by decide) rfl rfl (by decide) (by decide)
  have T04 := hpair_u 2 4 4 8 (by decide) (by decide) rfl rfl (by decide) (by decide)
  have T05 := hpair_u 3 5 5 9 (by decide) (by decide) rfl rfl (by decide) (by decide)
  have T12 := hpair_v 0 2 2 6 (by decide) (by decide) rfl rfl (by decide) (by decide)
  have T13 := hpair_v 1 3 3 7 (by decide) (by decide) rfl rfl (by decide) (by decide)
  have T14 := hpair_v 2 4 4 8 (by decide) (by decide) rfl rfl (by decide) (by decide)
  have T15 := hpair_v 3 5 5 9 (by decide) (by decide) rfl rfl (by decide) (by decide)
  have T23 := hpair_cc 0 1 2 3 2 6 3 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
  have T24 := hpair_cc 0 2 2 4 2 6 4 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
  have T25 := hpair_cc 0 3 2 5 2 6 5 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
  have T34 := hpair_cc 1 2 3 4 3 7 4 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
  have T35 := hpair_cc 1 3 3 5 3 7 5 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
  have T45 := hpair_cc 2 3 4 5 4 8 5 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨x 0, hmem 0 0 (by decide)⟩
    · exact ⟨x 1, hmem 1 1 (by decide)⟩
    · exact ⟨x 2, hmem 2 2 (by decide)⟩
    · exact ⟨x 3, hmem 3 3 (by decide)⟩
    · exact ⟨x 4, hmem 4 4 (by decide)⟩
    · exact ⟨x 5, hmem 5 5 (by decide)⟩
  · intro i j hij
    exact (Set.disjoint_image_iff hinj).2 (Finset.disjoint_coe.2 (idx24_disjoint i j hij))
  · intro i
    fin_cases i
    · show (Hᶜ.induce (B 0)).Connected
      have : B 0 = {u} := by simp [B, idx, x]
      rw [this]; exact connected_singleton Hᶜ u
    · show (Hᶜ.induce (B 1)).Connected
      have : B 1 = {v} := by simp [B, idx, x]
      rw [this]; exact connected_singleton Hᶜ v
    · show (Hᶜ.induce (B 2)).Connected
      have : B 2 = {a 0, b 0} := by simp [B, idx, x, Set.image_pair]
      rw [this]; exact connected_pair Hᶜ (hadjC (p := 2) (q := 6) (by decide) (hab 0))
    · show (Hᶜ.induce (B 3)).Connected
      have : B 3 = {a 1, b 1} := by simp [B, idx, x, Set.image_pair]
      rw [this]; exact connected_pair Hᶜ (hadjC (p := 3) (q := 7) (by decide) (hab 1))
    · show (Hᶜ.induce (B 4)).Connected
      have : B 4 = {a 2, b 2} := by simp [B, idx, x, Set.image_pair]
      rw [this]; exact connected_pair Hᶜ (hadjC (p := 4) (q := 8) (by decide) (hab 2))
    · show (Hᶜ.induce (B 5)).Connected
      have : B 5 = {a 3, b 3} := by simp [B, idx, x, Set.image_pair]
      rw [this]; exact connected_pair Hᶜ (hadjC (p := 5) (q := 9) (by decide) (hab 3))
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact T01 | exact Tsymm T01
      | exact T02 | exact Tsymm T02
      | exact T03 | exact Tsymm T03
      | exact T04 | exact Tsymm T04
      | exact T05 | exact Tsymm T05
      | exact T12 | exact Tsymm T12
      | exact T13 | exact Tsymm T13
      | exact T14 | exact Tsymm T14
      | exact T15 | exact Tsymm T15
      | exact T23 | exact Tsymm T23
      | exact T24 | exact Tsymm T24
      | exact T25 | exact Tsymm T25
      | exact T34 | exact Tsymm T34
      | exact T35 | exact Tsymm T35
      | exact T45 | exact Tsymm T45

/-! ### Reusable degree, enumeration, Hall matching, and maximal subcubic helpers -/

private lemma not_adj_of_three_neighbors (H : SimpleGraph (Fin 10)) [DecidableRel H.Adj]
    (hdeg : ∀ x, H.degree x ≤ 3) {x y₁ y₂ y₃ z : Fin 10}
    (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h23 : y₂ ≠ y₃)
    (hz1 : z ≠ y₁) (hz2 : z ≠ y₂) (hz3 : z ≠ y₃)
    (ha1 : H.Adj x y₁) (ha2 : H.Adj x y₂) (ha3 : H.Adj x y₃) :
    ¬ H.Adj x z := by
  intro haz
  have hsub : ({y₁, y₂, y₃, z} : Finset (Fin 10)) ⊆ H.neighborFinset x := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rw [H.mem_neighborFinset]
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : ({y₁, y₂, y₃, z} : Finset (Fin 10)).card = 4 := by
    rw [card_insert_of_notMem (by simp [h12, h13, hz1.symm]),
      card_insert_of_notMem (by simp [h23, hz2.symm]),
      card_insert_of_notMem (by simp [hz3.symm]), card_singleton]
  have hle := card_le_card hsub
  rw [hcard4, H.card_neighborFinset_eq_degree] at hle
  have := hdeg x
  omega

private lemma enum_finset {n : ℕ} (S : Finset (Fin 10)) (hS : S.card = n) :
    ∃ f : Fin n → Fin 10, Injective f ∧ ∀ x, x ∈ S ↔ ∃ i, f i = x := by
  let f : Fin n → Fin 10 := fun i => (S.equivFin.symm (Fin.cast hS.symm i)).1
  refine ⟨f, Subtype.val_injective.comp (S.equivFin.symm.injective.comp (Fin.cast_injective _)), ?_⟩
  intro x
  constructor
  · intro hx
    refine ⟨Fin.cast hS (S.equivFin ⟨x, hx⟩), ?_⟩
    simp [f]
  · rintro ⟨i, rfl⟩
    exact (S.equivFin.symm (Fin.cast hS.symm i)).2

private lemma hall_perm {n : ℕ} (M : Fin n → Fin n → Prop) [DecidableRel M]
    (h : ∀ s : Finset (Fin n),
      s.card ≤ (s.biUnion (fun i => Finset.univ.filter (fun j => M i j))).card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, M i (σ i) := by
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun i : Fin n => Finset.univ.filter (fun j => M i j))).mp h
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), fun i => ?_⟩
  have := hf_mem i
  simpa using this

private lemma inj_ten_of_partition {u v : Fin 10} (huv : u ≠ v)
    {A B : Finset (Fin 10)}
    (huA : u ∉ A) (hvA : v ∉ A) (huB : u ∉ B) (hvB : v ∉ B) (hAB : Disjoint A B)
    {a b : Fin 4 → Fin 10} (ha_inj : Injective a) (hb_inj : Injective b)
    (haA : ∀ i, a i ∈ A) (hbB : ∀ i, b i ∈ B) :
    Injective ![u, v, a 0, a 1, a 2, a 3, b 0, b 1, b 2, b 3] := by
  have hab_ne : ∀ i j : Fin 4, a i ≠ b j := fun i j h =>
    Finset.disjoint_left.mp hAB (haA i) (h ▸ hbB j)
  have hua : ∀ i : Fin 4, u ≠ a i := fun i h => huA (h ▸ haA i)
  have hva : ∀ i : Fin 4, v ≠ a i := fun i h => hvA (h ▸ haA i)
  have hub : ∀ i : Fin 4, u ≠ b i := fun i h => huB (h ▸ hbB i)
  have hvb : ∀ i : Fin 4, v ≠ b i := fun i h => hvB (h ▸ hbB i)
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp at hij <;>
    first
    | rfl
    | exact absurd hij huv | exact absurd hij.symm huv
    | exact absurd hij (hua _) | exact absurd hij.symm (hua _)
    | exact absurd hij (hva _) | exact absurd hij.symm (hva _)
    | exact absurd hij (hub _) | exact absurd hij.symm (hub _)
    | exact absurd hij (hvb _) | exact absurd hij.symm (hvb _)
    | exact absurd hij (hab_ne _ _) | exact absurd hij.symm (hab_ne _ _)
    | exact absurd (ha_inj hij) (by decide)
    | exact absurd (hb_inj hij) (by decide)

private def addEdge (H : SimpleGraph (Fin 10)) (u v : Fin 10) (huv : u ≠ v) :
    SimpleGraph (Fin 10) where
  Adj x y := H.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  symm := ⟨fun x y h => by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun x h => by
    rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact H.loopless.irrefl x h
    · exact huv h
    · exact huv h.symm⟩

open Classical in
private lemma exists_maximal_subcubic_aux :
    ∀ k : ℕ, ∀ H₀ : SimpleGraph (Fin 10),
      Fintype.card (Sym2 (Fin 10)) - H₀.edgeFinset.card ≤ k →
      (∀ x, H₀.degree x ≤ 3) →
      ∃ H : SimpleGraph (Fin 10), H₀ ≤ H ∧
        (∀ x, H.degree x ≤ 3) ∧
        (∀ u v, u ≠ v → ¬ H.Adj u v → H.degree u = 3 ∨ H.degree v = 3) := by
  intro k
  induction k with
  | zero =>
    intro H₀ hk hdeg
    refine ⟨H₀, le_rfl, hdeg, fun u v huv hnot => ?_⟩
    exfalso
    have hnot_mem : s(u, v) ∉ H₀.edgeFinset := by
      simp [SimpleGraph.mem_edgeFinset, hnot]
    have hlt : H₀.edgeFinset.card < Fintype.card (Sym2 (Fin 10)) := by
      calc H₀.edgeFinset.card
          < (insert s(u, v) H₀.edgeFinset).card := by
            rw [card_insert_of_notMem hnot_mem]; omega
        _ ≤ Fintype.card (Sym2 (Fin 10)) := card_le_univ _
    omega
  | succ k ih =>
    intro H₀ hk hdeg
    by_cases hex : ∃ u v : Fin 10, u ≠ v ∧ ¬ H₀.Adj u v ∧ H₀.degree u < 3 ∧ H₀.degree v < 3
    · obtain ⟨u, v, huv, hnot, hdu, hdv⟩ := hex
      let H₁ := addEdge H₀ u v huv
      have hle : H₀ ≤ H₁ := fun x y h => Or.inl h
      have hdeg1 : ∀ x, H₁.degree x ≤ 3 := by
        intro x
        rw [← H₁.card_neighborFinset_eq_degree]
        by_cases hxu : x = u
        · subst hxu
          have heq : H₁.neighborFinset x = insert v (H₀.neighborFinset x) := by
            ext y
            rw [SimpleGraph.mem_neighborFinset, mem_insert, SimpleGraph.mem_neighborFinset]
            dsimp only [H₁, addEdge]
            constructor
            · rintro (h | ⟨_, rfl⟩ | ⟨h, _⟩)
              · exact Or.inr h
              · exact Or.inl rfl
              · exact absurd h huv
            · rintro (rfl | h)
              · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              · exact Or.inl h
          rw [heq, card_insert_of_notMem (by rw [SimpleGraph.mem_neighborFinset]; exact hnot),
            H₀.card_neighborFinset_eq_degree]
          omega
        · by_cases hxv : x = v
          · subst hxv
            have heq : H₁.neighborFinset x = insert u (H₀.neighborFinset x) := by
              ext y
              rw [SimpleGraph.mem_neighborFinset, mem_insert, SimpleGraph.mem_neighborFinset]
              dsimp only [H₁, addEdge]
              constructor
              · rintro (h | ⟨h, _⟩ | ⟨_, rfl⟩)
                · exact Or.inr h
                · exact absurd h.symm huv
                · exact Or.inl rfl
              · rintro (rfl | h)
                · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
                · exact Or.inl h
            rw [heq, card_insert_of_notMem
              (by rw [SimpleGraph.mem_neighborFinset]; exact fun h => hnot h.symm),
              H₀.card_neighborFinset_eq_degree]
            omega
          · have heq : H₁.neighborFinset x = H₀.neighborFinset x := by
              ext y
              rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
              dsimp only [H₁, addEdge]
              constructor
              · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
                · exact h
                · exact absurd h hxu
                · exact absurd h hxv
              · exact Or.inl
            rw [heq, H₀.card_neighborFinset_eq_degree]
            exact hdeg x
      have hcard_lt : H₀.edgeFinset.card < H₁.edgeFinset.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨s(u, v), ?_, ?_⟩
          · rw [SimpleGraph.mem_edgeFinset]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · rw [SimpleGraph.mem_edgeFinset]; exact hnot
        · intro e he
          simp only [SimpleGraph.mem_edgeFinset] at he ⊢
          exact SimpleGraph.edgeSet_mono hle he
      have hcard_le : H₁.edgeFinset.card ≤ Fintype.card (Sym2 (Fin 10)) := card_le_univ _
      obtain ⟨H, h1H, hdegH, hmaxH⟩ := ih H₁ (by omega) hdeg1
      exact ⟨H, hle.trans h1H, hdegH, hmaxH⟩
    · push Not at hex
      refine ⟨H₀, le_rfl, hdeg, fun u v huv hnot => ?_⟩
      have h1 := hex u v huv hnot
      have hdu := hdeg u
      have hdv := hdeg v
      by_cases hu3 : H₀.degree u = 3
      · exact Or.inl hu3
      · have h2 := h1 (by omega)
        exact Or.inr (by omega)

/-! ### Case 1: Some non-edge u, v has at least two common neighbors -/

private lemma case_common2 (H : SimpleGraph (Fin 10)) [DecidableRel H.Adj]
    (hdeg : ∀ x, H.degree x ≤ 3)
    (hmax : ∀ u v, u ≠ v → ¬ H.Adj u v → H.degree u = 3 ∨ H.degree v = 3)
    (u v : Fin 10) (huv : u ≠ v) (hnot : ¬ H.Adj u v)
    (hcom : 2 ≤ (H.neighborFinset u ∩ H.neighborFinset v).card) :
    HasK6Minor Hᶜ := by
  -- Pick two distinct common neighbors c0, c1
  obtain ⟨c0, hc0, c1, hc1, hc01⟩ := Finset.one_lt_card.mp (by omega : 1 < (H.neighborFinset u ∩ H.neighborFinset v).card)
  rw [mem_inter, H.mem_neighborFinset, H.mem_neighborFinset] at hc0 hc1
  let S : Finset (Fin 10) := H.neighborFinset u ∪ H.neighborFinset v
  have huS : u ∉ S := by
    simp only [S, mem_union, H.mem_neighborFinset, not_or]
    exact ⟨H.loopless.irrefl u, fun h => hnot h.symm⟩
  have hvS : v ∉ S := by
    simp only [S, mem_union, H.mem_neighborFinset, not_or]
    exact ⟨hnot, H.loopless.irrefl v⟩
  have hS_card_le : S.card ≤ 4 := by
    have hiu := Finset.card_union_add_card_inter (H.neighborFinset u) (H.neighborFinset v)
    have hdu : (H.neighborFinset u).card ≤ 3 := by rw [H.card_neighborFinset_eq_degree]; exact hdeg u
    have hdv : (H.neighborFinset v).card ≤ 3 := by rw [H.card_neighborFinset_eq_degree]; exact hdeg v
    dsimp only [S]
    omega
  have hS_card_ge : 3 ≤ S.card := by
    rcases hmax u v huv hnot with hu3 | hv3
    · have : (H.neighborFinset u).card = 3 := by rw [H.card_neighborFinset_eq_degree]; exact hu3
      have hsub : H.neighborFinset u ⊆ S := subset_union_left
      have := card_le_card hsub
      omega
    · have : (H.neighborFinset v).card = 3 := by rw [H.card_neighborFinset_eq_degree]; exact hv3
      have hsub : H.neighborFinset v ⊆ S := subset_union_right
      have := card_le_card hsub
      omega
  have hc0S : c0 ∈ S := mem_union.mpr (Or.inl ((H.mem_neighborFinset u c0).mpr hc0.1))
  have hc1S : c1 ∈ S := mem_union.mpr (Or.inl ((H.mem_neighborFinset u c1).mpr hc1.1))
  -- Pick a2 in S \ {c0, c1}
  have hS_diff_pos : 0 < (S \ {c0, c1}).card := by
    have hsub : ({c0, c1} : Finset (Fin 10)) ⊆ S := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    rw [card_sdiff_of_subset hsub, card_pair hc01]
    omega
  obtain ⟨a2, ha2_mem⟩ := card_pos.mp hS_diff_pos
  rw [mem_sdiff, mem_insert, mem_singleton, not_or] at ha2_mem
  obtain ⟨ha2S, ha2_ne0', ha2_ne1'⟩ := ha2_mem
  have ha2_ne0 : a2 ≠ c0 := ha2_ne0'
  have ha2_ne1 : a2 ≠ c1 := ha2_ne1'
  -- Let R = univ \ {u, v}, size 8, S ⊆ R
  let R : Finset (Fin 10) := Finset.univ \ {u, v}
  have hSR : S ⊆ R := by
    intro x hx
    rw [mem_sdiff, mem_insert, mem_singleton, not_or]
    exact ⟨mem_univ x, fun h => huS (h ▸ hx), fun h => hvS (h ▸ hx)⟩
  have hR_card : R.card = 8 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair huv]
  -- Pick a3 in R \ {c0, c1, a2} so that S ⊆ {c0, c1, a2, a3}
  have ha3_ex : ∃ a3 ∈ R, a3 ≠ c0 ∧ a3 ≠ c1 ∧ a3 ≠ a2 ∧ S ⊆ {c0, c1, a2, a3} := by
    by_cases hS3 : S.card = 3
    · have hsub3 : ({c0, c1, a2} : Finset (Fin 10)) ⊆ S := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hcard3 : ({c0, c1, a2} : Finset (Fin 10)).card = 3 := by
        rw [card_insert_of_notMem (by simp [hc01, ha2_ne0.symm]),
          card_insert_of_notMem (by simp [ha2_ne1.symm]), card_singleton]
      have hSeq : S = {c0, c1, a2} := (eq_of_subset_of_card_le hsub3 (by omega)).symm
      have hpos : 0 < (R \ {c0, c1, a2}).card := by
        rw [card_sdiff_of_subset (hSeq ▸ hSR), hcard3, hR_card]; omega
      obtain ⟨a3, ha3⟩ := card_pos.mp hpos
      rw [mem_sdiff, mem_insert, mem_insert, mem_singleton, not_or, not_or] at ha3
      refine ⟨a3, ha3.1, ha3.2.1, ha3.2.2.1, ha3.2.2.2, ?_⟩
      rw [hSeq]
      intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> simp
    · have hS4 : S.card = 4 := by omega
      have hsub3 : ({c0, c1, a2} : Finset (Fin 10)) ⊆ S := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hcard3 : ({c0, c1, a2} : Finset (Fin 10)).card = 3 := by
        rw [card_insert_of_notMem (by simp [hc01, ha2_ne0.symm]),
          card_insert_of_notMem (by simp [ha2_ne1.symm]), card_singleton]
      have hpos : 0 < (S \ {c0, c1, a2}).card := by rw [card_sdiff_of_subset hsub3, hcard3, hS4]; omega
      obtain ⟨a3, ha3⟩ := card_pos.mp hpos
      rw [mem_sdiff, mem_insert, mem_insert, mem_singleton, not_or, not_or] at ha3
      have hsub4 : ({c0, c1, a2, a3} : Finset (Fin 10)) ⊆ S := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hc0S
        · exact hc1S
        · exact ha2S
        · exact ha3.1
      have hcard4 : ({c0, c1, a2, a3} : Finset (Fin 10)).card = 4 := by
        rw [card_insert_of_notMem (by simp [hc01, ha2_ne0.symm, Ne.symm ha3.2.1]),
          card_insert_of_notMem (by simp [ha2_ne1.symm, Ne.symm ha3.2.2.1]),
          card_insert_of_notMem (by simp [Ne.symm ha3.2.2.2]), card_singleton]
      have hSeq : S = {c0, c1, a2, a3} := (eq_of_subset_of_card_le hsub4 (by omega)).symm
      exact ⟨a3, hSR ha3.1, ha3.2.1, ha3.2.2.1, ha3.2.2.2, hSeq.subset⟩
  obtain ⟨a3, ha3R, ha3_ne0, ha3_ne1, ha3_ne2, hSA⟩ := ha3_ex
  let A : Finset (Fin 10) := {c0, c1, a2, a3}
  have hA_card : A.card = 4 := by
    rw [card_insert_of_notMem (by simp [hc01, ha2_ne0.symm, ha3_ne0.symm]),
      card_insert_of_notMem (by simp [ha2_ne1.symm, ha3_ne1.symm]),
      card_insert_of_notMem (by simp [ha3_ne2.symm]), card_singleton]
  have hAR : A ⊆ R := by
    intro x hx; simp only [A, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hSR hc0S
    · exact hSR hc1S
    · exact hSR ha2S
    · exact ha3R
  let B : Finset (Fin 10) := R \ A
  have hB_card : B.card = 4 := by rw [card_sdiff_of_subset hAR, hR_card, hA_card]
  obtain ⟨b0, hb0_inj, hb0_mem⟩ := enum_finset B hB_card
  let a : Fin 4 → Fin 10 := ![c0, c1, a2, a3]
  have ha_inj : Injective a := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [a] at hij <;>
      first
      | rfl
      | exact absurd hij hc01 | exact absurd hij.symm hc01
      | exact absurd hij ha2_ne0.symm | exact absurd hij.symm ha2_ne0.symm
      | exact absurd hij ha2_ne1.symm | exact absurd hij.symm ha2_ne1.symm
      | exact absurd hij ha3_ne0.symm | exact absurd hij.symm ha3_ne0.symm
      | exact absurd hij ha3_ne1.symm | exact absurd hij.symm ha3_ne1.symm
      | exact absurd hij ha3_ne2.symm | exact absurd hij.symm ha3_ne2.symm
  have haA : ∀ i : Fin 4, a i ∈ A := by
    intro i; fin_cases i <;> simp [a, A]
  have hb0B : ∀ j : Fin 4, b0 j ∈ B := fun j => (hb0_mem (b0 j)).mpr ⟨j, rfl⟩
  have huA : u ∉ A := fun h => by have := hAR h; simp [R] at this
  have hvA : v ∉ A := fun h => by have := hAR h; simp [R] at this
  have huB : u ∉ B := fun h => by have := (mem_sdiff.mp h).1; simp [R] at this
  have hvB : v ∉ B := fun h => by have := (mem_sdiff.mp h).1; simp [R] at this
  have hAB : Disjoint A B := disjoint_sdiff
  have hB_not_u : ∀ j : Fin 4, ¬ H.Adj u (b0 j) := by
    intro j hadj
    have hmemS : b0 j ∈ S := mem_union.mpr (Or.inl ((H.mem_neighborFinset u _).mpr hadj))
    exact (mem_sdiff.mp (hb0B j)).2 (hSA hmemS)
  have hB_not_v : ∀ j : Fin 4, ¬ H.Adj v (b0 j) := by
    intro j hadj
    have hmemS : b0 j ∈ S := mem_union.mpr (Or.inr ((H.mem_neighborFinset v _).mpr hadj))
    exact (mem_sdiff.mp (hb0B j)).2 (hSA hmemS)
  have ha_u_ne : ∀ i : Fin 4, u ≠ a i := fun i h => huA (h ▸ haA i)
  have ha_v_ne : ∀ i : Fin 4, v ≠ a i := fun i h => hvA (h ▸ haA i)
  have hb_u_ne : ∀ j : Fin 4, u ≠ b0 j := fun j h => huB (h ▸ hb0B j)
  have hb_v_ne : ∀ j : Fin 4, v ≠ b0 j := fun j h => hvB (h ▸ hb0B j)
  -- Degree bounds into B
  have hdegB_01 : ∀ i : Fin 4, (i = 0 ∨ i = 1) →
      (Finset.univ.filter (fun j : Fin 4 => H.Adj (a i) (b0 j))).card ≤ 1 := by
    intro i hi
    have hau : H.Adj (a i) u := by rcases hi with rfl | rfl; exact hc0.1.symm; exact hc1.1.symm
    have hav : H.Adj (a i) v := by rcases hi with rfl | rfl; exact hc0.2.symm; exact hc1.2.symm
    by_contra hgt
    push Not at hgt
    obtain ⟨j1, hj1, j2, hj2, hj12⟩ := Finset.one_lt_card.mp hgt
    simp only [mem_filter, mem_univ, true_and] at hj1 hj2
    exact not_adj_of_three_neighbors H hdeg huv (hb_u_ne j1) (hb_v_ne j1)
      (hb_u_ne j2).symm (hb_v_ne j2).symm (hb0_inj.ne hj12).symm hau hav hj1 hj2
  have hdegB_2 : (Finset.univ.filter (fun j : Fin 4 => H.Adj (a 2) (b0 j))).card ≤ 2 := by
    have h2uv : H.Adj (a 2) u ∨ H.Adj (a 2) v := by
      have := mem_union.mp ha2S
      rcases this with h | h
      · exact Or.inl ((H.mem_neighborFinset u a2).mp h).symm
      · exact Or.inr ((H.mem_neighborFinset v a2).mp h).symm
    have hsub : (Finset.univ.filter (fun j : Fin 4 => H.Adj (a 2) (b0 j))).image b0 ⊆
        (H.neighborFinset (a 2)).erase (if H.Adj (a 2) u then u else v) := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      simp only [mem_filter, mem_univ, true_and] at hj
      rw [mem_erase, H.mem_neighborFinset]
      refine ⟨?_, hj⟩
      split_ifs
      · exact (hb_u_ne j).symm
      · exact (hb_v_ne j).symm
    have hmem_uv : (if H.Adj (a 2) u then u else v) ∈ H.neighborFinset (a 2) := by
      rw [H.mem_neighborFinset]
      split_ifs with h
      · exact h
      · exact h2uv.resolve_left h
    have hle := card_le_card hsub
    rw [card_image_of_injective _ hb0_inj, card_erase_of_mem hmem_uv,
      H.card_neighborFinset_eq_degree] at hle
    have := hdeg (a 2)
    omega
  have hdegB_any : ∀ i : Fin 4,
      (Finset.univ.filter (fun j : Fin 4 => H.Adj (a i) (b0 j))).card ≤ 3 := by
    intro i
    have hsub : (Finset.univ.filter (fun j : Fin 4 => H.Adj (a i) (b0 j))).image b0 ⊆
        H.neighborFinset (a i) := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      simp only [mem_filter, mem_univ, true_and] at hj
      exact (H.mem_neighborFinset _ _).mpr hj
    have hle := card_le_card hsub
    rw [card_image_of_injective _ hb0_inj, H.card_neighborFinset_eq_degree] at hle
    exact hle.trans (hdeg (a i))
  -- Hall matching M i j := ¬ H.Adj (a i) (b0 j)
  let M : Fin 4 → Fin 4 → Prop := fun i j => ¬ H.Adj (a i) (b0 j)
  have hHall : ∀ s : Finset (Fin 4),
      s.card ≤ (s.biUnion (fun i => Finset.univ.filter (fun j => M i j))).card := by
    intro s
    set N := s.biUnion (fun i => Finset.univ.filter (fun j => M i j))
    have hs4 : s.card ≤ 4 := by
      calc s.card ≤ Fintype.card (Fin 4) := card_le_univ s
        _ = 4 := Fintype.card_fin 4
    have hsingle : ∀ i ∈ s, 4 - (Finset.univ.filter (fun j : Fin 4 => H.Adj (a i) (b0 j))).card ≤ N.card := by
      intro i hi
      have hsub : Finset.univ.filter (fun j : Fin 4 => M i j) ⊆ N :=
        subset_biUnion_of_mem (fun i => Finset.univ.filter (fun j => M i j)) hi
      have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4)))
        (p := fun j => H.Adj (a i) (b0 j))
      rw [card_univ, Fintype.card_fin] at hcomp
      have hle := card_le_card hsub
      change (Finset.univ.filter (fun j : Fin 4 => ¬ H.Adj (a i) (b0 j))).card ≤ N.card at hle
      omega
    by_cases hs0 : s.card = 0
    · omega
    · by_cases hs1 : s.card = 1
      · obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < s.card)
        have := hsingle i hi
        have := hdegB_any i
        omega
      · by_cases hs2 : s.card = 2
        · have hex_ne3 : ∃ i ∈ s, i ≠ 3 := by
            by_contra hall
            push Not at hall
            have hsub : s ⊆ ({3} : Finset (Fin 4)) := fun i hi => mem_singleton.mpr (hall i hi)
            have := card_le_card hsub
            rw [card_singleton] at this
            omega
          obtain ⟨i, hi, hi3⟩ := hex_ne3
          have h1 := hsingle i hi
          have h2 : (Finset.univ.filter (fun j : Fin 4 => H.Adj (a i) (b0 j))).card ≤ 2 := by
            fin_cases i
            · exact (hdegB_01 0 (Or.inl rfl)).trans (by omega)
            · exact (hdegB_01 1 (Or.inr rfl)).trans (by omega)
            · exact hdegB_2
            · exact absurd rfl hi3
          omega
        · by_cases hs3 : s.card = 3
          · by_contra hlt
            push Not at hlt
            have hcomp_card : 2 ≤ (Finset.univ \ N).card := by
              rw [card_sdiff_of_subset (subset_univ N), card_univ, Fintype.card_fin]; omega
            obtain ⟨j1, hj1, j2, hj2, hj12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ N).card)
            have h01_in : 0 ∈ s ∨ 1 ∈ s := by
              by_contra hneither
              push Not at hneither
              have hsub : s ⊆ ({2, 3} : Finset (Fin 4)) := by
                intro i hi
                fin_cases i
                · exact absurd hi hneither.1
                · exact absurd hi hneither.2
                · simp
                · simp
              have := card_le_card hsub
              rw [card_pair (by decide)] at this
              omega
            have hall_adj : ∀ i ∈ s, ∀ j ∈ Finset.univ \ N, H.Adj (a i) (b0 j) := by
              intro i hi j hj
              by_contra hna
              have hjN : j ∈ N := mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ j, hna⟩⟩
              exact (mem_sdiff.mp hj).2 hjN
            rcases h01_in with h0s | h1s
            · exact not_adj_of_three_neighbors H hdeg huv (hb_u_ne j1) (hb_v_ne j1)
                (hb_u_ne j2).symm (hb_v_ne j2).symm (hb0_inj.ne hj12).symm
                hc0.1.symm hc0.2.symm (hall_adj 0 h0s j1 hj1) (hall_adj 0 h0s j2 hj2)
            · exact not_adj_of_three_neighbors H hdeg huv (hb_u_ne j1) (hb_v_ne j1)
                (hb_u_ne j2).symm (hb_v_ne j2).symm (hb0_inj.ne hj12).symm
                hc1.1.symm hc1.2.symm (hall_adj 1 h1s j1 hj1) (hall_adj 1 h1s j2 hj2)
          · have hs_eq4 : s.card = 4 := by omega
            have hs_univ : s = Finset.univ := eq_univ_of_card s (by rw [hs_eq4, Fintype.card_fin])
            by_contra hlt
            push Not at hlt
            have hcomp_pos : 0 < (Finset.univ \ N).card := by
              rw [card_sdiff_of_subset (subset_univ N), card_univ, Fintype.card_fin]; omega
            obtain ⟨j, hj⟩ := card_pos.mp hcomp_pos
            have hadj_all : ∀ i : Fin 4, H.Adj (b0 j) (a i) := by
              intro i
              by_contra hna
              have hjN : j ∈ N := mem_biUnion.mpr ⟨i, hs_univ ▸ mem_univ i,
                mem_filter.mpr ⟨mem_univ j, fun h => hna h.symm⟩⟩
              exact (mem_sdiff.mp hj).2 hjN
            exact not_adj_of_three_neighbors H hdeg (ha_inj.ne (by decide : (0 : Fin 4) ≠ 1))
              (ha_inj.ne (by decide : (0 : Fin 4) ≠ 2)) (ha_inj.ne (by decide : (1 : Fin 4) ≠ 2))
              (ha_inj.ne (by decide : (3 : Fin 4) ≠ 0)) (ha_inj.ne (by decide : (3 : Fin 4) ≠ 1))
              (ha_inj.ne (by decide : (3 : Fin 4) ≠ 2))
              (hadj_all 0) (hadj_all 1) (hadj_all 2) (hadj_all 3)
  obtain ⟨σ, hσ⟩ := hall_perm M hHall
  let b : Fin 4 → Fin 10 := fun i => b0 (σ i)
  have hb_inj : Injective b := hb0_inj.comp σ.injective
  have hbB : ∀ i : Fin 4, b i ∈ B := fun i => hb0B (σ i)
  have hab : ∀ i : Fin 4, ¬ H.Adj (a i) (b i) := hσ
  -- Helper: any permutation π of b avoiding H-edges and avoiding K_{2,2} on {2, 3} gives HasK6Minor Hᶜ
  have use_perm : ∀ π : Equiv.Perm (Fin 4),
      (∀ i : Fin 4, ¬ H.Adj (a i) (b (π i))) →
      ¬ (H.Adj (a 2) (a 3) ∧ H.Adj (a 2) (b (π 3)) ∧
         H.Adj (b (π 2)) (a 3) ∧ H.Adj (b (π 2)) (b (π 3))) →
      HasK6Minor Hᶜ := by
    intro π hπ_ab hπ_no23
    let b' : Fin 4 → Fin 10 := fun i => b (π i)
    have hb'_inj : Injective b' := hb_inj.comp π.injective
    have hb'B : ∀ i : Fin 4, b' i ∈ B := fun i => hbB (π i)
    have hinj := inj_ten_of_partition huv huA hvA huB hvB hAB ha_inj hb'_inj haA hb'B
    have hno_k22_01 : ∀ (i j : Fin 4), (i = 0 ∨ i = 1) → i ≠ j →
        ¬ (H.Adj (a i) (a j) ∧ H.Adj (a i) (b' j)) := by
      intro i j hi hij ⟨h1, h2⟩
      have hau : H.Adj (a i) u := by rcases hi with rfl | rfl; exact hc0.1.symm; exact hc1.1.symm
      have hav : H.Adj (a i) v := by rcases hi with rfl | rfl; exact hc0.2.symm; exact hc1.2.symm
      have hab_ne : a j ≠ b' j := fun h => Finset.disjoint_left.mp hAB (haA j) (h ▸ hb'B j)
      exact not_adj_of_three_neighbors H hdeg huv (ha_u_ne j) (ha_v_ne j)
        (hb_u_ne (σ (π j))).symm (hb_v_ne (σ (π j))).symm hab_ne.symm hau hav h1 h2
    refine pat24 H u v a b' hinj hnot hπ_ab
      (fun i => Or.inr (hB_not_u (σ (π i))))
      (fun i => Or.inr (hB_not_v (σ (π i)))) ?_
    intro i j hij
    by_cases hi0 : i = 0 ∨ i = 1
    · by_contra hall; push Not at hall
      exact hno_k22_01 i j hi0 hij ⟨hall.1, hall.2.1⟩
    · by_cases hj0 : j = 0 ∨ j = 1
      · by_contra hall; push Not at hall
        exact hno_k22_01 j i hj0 hij.symm ⟨hall.1.symm, hall.2.2.1.symm⟩
      · have hij23 : (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) := by
          fin_cases i <;> fin_cases j <;> simp_all
        by_contra hall; push Not at hall
        rcases hij23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hπ_no23 hall
        · exact hπ_no23 ⟨hall.1.symm, hall.2.2.1.symm, hall.2.1.symm, hall.2.2.2.symm⟩
  -- Check identity matching first; if it fails, we have the 4-edge K_{2,2} on {a 2, b 2, a 3, b 3}
  by_cases hk22 : H.Adj (a 2) (a 3) ∧ H.Adj (a 2) (b 3) ∧ H.Adj (b 2) (a 3) ∧ H.Adj (b 2) (b 3)
  · obtain ⟨ha2a3, ha2b3, hb2a3, hb2b3⟩ := hk22
    -- Distinctness shortcuts among {a 0, a 1, a 2, a 3, b 0, b 1, b 2, b 3, u, v}
    have hab_ne : ∀ i j : Fin 4, a i ≠ b j := fun i j h =>
      Finset.disjoint_left.mp hAB (haA i) (h ▸ hbB j)
    have ha_ne : ∀ {i j : Fin 4}, i ≠ j → a i ≠ a j := fun h => ha_inj.ne h
    have hb_ne : ∀ {i j : Fin 4}, i ≠ j → b i ≠ b j := fun h => hb_inj.ne h
    -- a 2 has a neighbor w2 ∈ {u, v}, plus a 3 and b 3 -> a 2 has NO other neighbors (in particular b 0, b 1)
    have ha2_not_b : ∀ k : Fin 4, k ≠ 3 → ¬ H.Adj (a 2) (b k) := by
      intro k hk3
      have h2uv : H.Adj (a 2) u ∨ H.Adj (a 2) v := by
        rcases mem_union.mp ha2S with h | h
        · exact Or.inl ((H.mem_neighborFinset u a2).mp h).symm
        · exact Or.inr ((H.mem_neighborFinset v a2).mp h).symm
      rcases h2uv with h2u | h2v
      · exact not_adj_of_three_neighbors H hdeg (ha_u_ne 3) (hb_u_ne (σ 3)) (hab_ne 3 3)
          (hb_u_ne (σ k)).symm (hab_ne 3 k).symm (hb_ne hk3) h2u ha2a3 ha2b3
      · exact not_adj_of_three_neighbors H hdeg (ha_v_ne 3) (hb_v_ne (σ 3)) (hab_ne 3 3)
          (hb_v_ne (σ k)).symm (hab_ne 3 k).symm (hb_ne hk3) h2v ha2a3 ha2b3
    have ha2b0 : ¬ H.Adj (a 2) (b 0) := ha2_not_b 0 (by decide)
    have ha2b1 : ¬ H.Adj (a 2) (b 1) := ha2_not_b 1 (by decide)
    -- Case split on H.Adj (a 0) (b 2)
    by_cases ha0b2 : H.Adj (a 0) (b 2)
    · -- b 2 already has 3 neighbors {a 3, b 3, a 0} -> ¬ H.Adj (a 1) (b 2)
      have ha1b2 : ¬ H.Adj (a 1) (b 2) := by
        intro h
        exact not_adj_of_three_neighbors H hdeg (hab_ne 3 3) (ha_ne (by decide : (3 : Fin 4) ≠ 0))
          (hab_ne 0 3).symm (ha_ne (by decide : (1 : Fin 4) ≠ 3)) (hab_ne 1 3)
          (ha_ne (by decide : (1 : Fin 4) ≠ 0)) hb2a3 hb2b3 ha0b2.symm h.symm
      -- Try Swap 2: π = swap 1 2 -> pairs (a0,b0), (a1,b2), (a2,b1), (a3,b3)
      by_cases hkill2 : H.Adj (b 1) (a 3) ∧ H.Adj (b 1) (b 3)
      · -- a 3 has 3 neighbors {a 2, b 2, b 1} -> ¬ H.Adj (a 3) (b 0)
        have ha3b0 : ¬ H.Adj (a 3) (b 0) :=
          not_adj_of_three_neighbors H hdeg (hab_ne 2 2) (hab_ne 2 1)
            (hb_ne (by decide : (2 : Fin 4) ≠ 1)) (hab_ne 2 0).symm
            (hb_ne (by decide : (0 : Fin 4) ≠ 2)) (hb_ne (by decide : (0 : Fin 4) ≠ 1))
            ha2a3.symm hb2a3.symm hkill2.1.symm
        -- b 3 has 3 neighbors {a 2, b 2, b 1} -> ¬ H.Adj (a 0) (b 3)
        have ha0b3 : ¬ H.Adj (a 0) (b 3) := by
          intro h
          exact not_adj_of_three_neighbors H hdeg (hab_ne 2 2) (hab_ne 2 1)
            (hb_ne (by decide : (2 : Fin 4) ≠ 1)) (ha_ne (by decide : (0 : Fin 4) ≠ 2))
            (hab_ne 0 2) (hab_ne 0 1) ha2b3.symm hb2b3.symm hkill2.2.symm h.symm
        -- Swap 3: π = swap 0 3 -> pairs (a0,b3), (a1,b1), (a2,b2), (a3,b0)
        refine use_perm (Equiv.swap (0 : Fin 4) 3) ?_ ?_
        · intro i
          fin_cases i
          · simpa [Equiv.swap_apply_def] using ha0b3
          · simpa [Equiv.swap_apply_def] using hab 1
          · simpa [Equiv.swap_apply_def] using hab 2
          · simpa [Equiv.swap_apply_def] using ha3b0
        · intro h
          exact ha2b0 (by simpa [Equiv.swap_apply_def] using h.2.1)
      · -- Swap 2 succeeds!
        refine use_perm (Equiv.swap (1 : Fin 4) 2) ?_ ?_
        · intro i
          fin_cases i
          · simpa [Equiv.swap_apply_def] using hab 0
          · simpa [Equiv.swap_apply_def] using ha1b2
          · simpa [Equiv.swap_apply_def] using ha2b1
          · simpa [Equiv.swap_apply_def] using hab 3
        · intro h
          exact hkill2 ⟨by simpa [Equiv.swap_apply_def] using h.2.2.1,
            by simpa [Equiv.swap_apply_def] using h.2.2.2⟩
    · -- ¬ H.Adj (a 0) (b 2). Try Swap 1: π = swap 0 2 -> pairs (a0,b2), (a1,b1), (a2,b0), (a3,b3)
      by_cases hkill1 : H.Adj (b 0) (a 3) ∧ H.Adj (b 0) (b 3)
      · -- a 3 has 3 neighbors {a 2, b 2, b 0} -> ¬ H.Adj (a 3) (b 1)
        have ha3b1 : ¬ H.Adj (a 3) (b 1) :=
          not_adj_of_three_neighbors H hdeg (hab_ne 2 2) (hab_ne 2 0)
            (hb_ne (by decide : (2 : Fin 4) ≠ 0)) (hab_ne 2 1).symm
            (hb_ne (by decide : (1 : Fin 4) ≠ 2)) (hb_ne (by decide : (1 : Fin 4) ≠ 0))
            ha2a3.symm hb2a3.symm hkill1.1.symm
        -- b 3 has 3 neighbors {a 2, b 2, b 0} -> ¬ H.Adj (a 1) (b 3)
        have ha1b3 : ¬ H.Adj (a 1) (b 3) := by
          intro h
          exact not_adj_of_three_neighbors H hdeg (hab_ne 2 2) (hab_ne 2 0)
            (hb_ne (by decide : (2 : Fin 4) ≠ 0)) (ha_ne (by decide : (1 : Fin 4) ≠ 2))
            (hab_ne 1 2) (hab_ne 1 0) ha2b3.symm hb2b3.symm hkill1.2.symm h.symm
        -- Swap 4: π = swap 1 3 -> pairs (a0,b0), (a1,b3), (a2,b2), (a3,b1)
        refine use_perm (Equiv.swap (1 : Fin 4) 3) ?_ ?_
        · intro i
          fin_cases i
          · simpa [Equiv.swap_apply_def] using hab 0
          · simpa [Equiv.swap_apply_def] using ha1b3
          · simpa [Equiv.swap_apply_def] using hab 2
          · simpa [Equiv.swap_apply_def] using ha3b1
        · intro h
          exact ha2b1 (by simpa [Equiv.swap_apply_def] using h.2.1)
      · -- Swap 1 succeeds!
        refine use_perm (Equiv.swap (0 : Fin 4) 2) ?_ ?_
        · intro i
          fin_cases i
          · simpa [Equiv.swap_apply_def] using ha0b2
          · simpa [Equiv.swap_apply_def] using hab 1
          · simpa [Equiv.swap_apply_def] using ha2b0
          · simpa [Equiv.swap_apply_def] using hab 3
        · intro h
          exact hkill1 ⟨by simpa [Equiv.swap_apply_def] using h.2.2.1,
            by simpa [Equiv.swap_apply_def] using h.2.2.2⟩
  · exact use_perm (Equiv.refl _) hab hk22

/-! ### Case 2: H contains a K_4 -/

private lemma case_k4 (H : SimpleGraph (Fin 10)) [DecidableRel H.Adj]
    (hdeg : ∀ x, H.degree x ≤ 3)
    (k : Fin 4 → Fin 10) (hk_inj : Injective k)
    (hk_adj : ∀ i j : Fin 4, i ≠ j → H.Adj (k i) (k j)) :
    HasK6Minor Hᶜ := by
  classical
  let K : Finset (Fin 10) := Finset.univ.image k
  have hK_card : K.card = 4 := by
    rw [card_image_of_injective _ hk_inj, card_univ, Fintype.card_fin]
  have hK_iso : ∀ (i : Fin 4) (x : Fin 10), x ∉ K → ¬ H.Adj (k i) x := by
    intro i x hx
    have hxk : ∀ j : Fin 4, x ≠ k j := fun j h => hx (mem_image.mpr ⟨j, mem_univ j, h.symm⟩)
    fin_cases i
    · exact not_adj_of_three_neighbors H hdeg (hk_inj.ne (by decide : (1 : Fin 4) ≠ 2))
        (hk_inj.ne (by decide : (1 : Fin 4) ≠ 3)) (hk_inj.ne (by decide : (2 : Fin 4) ≠ 3))
        (hxk 1) (hxk 2) (hxk 3) (hk_adj 0 1 (by decide)) (hk_adj 0 2 (by decide)) (hk_adj 0 3 (by decide))
    · exact not_adj_of_three_neighbors H hdeg (hk_inj.ne (by decide : (0 : Fin 4) ≠ 2))
        (hk_inj.ne (by decide : (0 : Fin 4) ≠ 3)) (hk_inj.ne (by decide : (2 : Fin 4) ≠ 3))
        (hxk 0) (hxk 2) (hxk 3) (hk_adj 1 0 (by decide)) (hk_adj 1 2 (by decide)) (hk_adj 1 3 (by decide))
    · exact not_adj_of_three_neighbors H hdeg (hk_inj.ne (by decide : (0 : Fin 4) ≠ 1))
        (hk_inj.ne (by decide : (0 : Fin 4) ≠ 3)) (hk_inj.ne (by decide : (1 : Fin 4) ≠ 3))
        (hxk 0) (hxk 1) (hxk 3) (hk_adj 2 0 (by decide)) (hk_adj 2 1 (by decide)) (hk_adj 2 3 (by decide))
    · exact not_adj_of_three_neighbors H hdeg (hk_inj.ne (by decide : (0 : Fin 4) ≠ 1))
        (hk_inj.ne (by decide : (0 : Fin 4) ≠ 2)) (hk_inj.ne (by decide : (1 : Fin 4) ≠ 2))
        (hxk 0) (hxk 1) (hxk 2) (hk_adj 3 0 (by decide)) (hk_adj 3 1 (by decide)) (hk_adj 3 2 (by decide))
  let R6 : Finset (Fin 10) := Finset.univ \ K
  have hR6_card : R6.card = 6 := by rw [card_sdiff_of_subset (subset_univ K), card_univ, Fintype.card_fin, hK_card]
  obtain ⟨u, huR6⟩ := card_pos.mp (by omega : 0 < R6.card)
  have hdiff_pos : 0 < ((R6.erase u) \ H.neighborFinset u).card := by
    have h1 : (R6.erase u).card = 5 := by rw [card_erase_of_mem huR6, hR6_card]
    have h2 : (H.neighborFinset u).card ≤ 3 := by rw [H.card_neighborFinset_eq_degree]; exact hdeg u
    have h3 := card_sdiff_add_card_inter (R6.erase u) (H.neighborFinset u)
    have h4 : ((R6.erase u) ∩ H.neighborFinset u).card ≤ (H.neighborFinset u).card :=
      card_le_card inter_subset_right
    omega
  obtain ⟨v, hv⟩ := card_pos.mp hdiff_pos
  rw [mem_sdiff, mem_erase, H.mem_neighborFinset] at hv
  obtain ⟨⟨hvu, hvR6⟩, huv_not⟩ := hv
  let B : Finset (Fin 10) := R6 \ {u, v}
  have huv_sub : ({u, v} : Finset (Fin 10)) ⊆ R6 := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
  have hB_card : B.card = 4 := by rw [card_sdiff_of_subset huv_sub, hR6_card, card_pair hvu.symm]
  obtain ⟨b, hb_inj, hb_mem⟩ := enum_finset B hB_card
  have huK : u ∉ K := (mem_sdiff.mp huR6).2
  have hvK : v ∉ K := (mem_sdiff.mp hvR6).2
  have huB : u ∉ B := by simp [B]
  have hvB : v ∉ B := by simp [B]
  have hKB : Disjoint K B := by
    rw [Finset.disjoint_left]
    intro x hxK hxB
    exact (mem_sdiff.mp (mem_sdiff.mp hxB).1).2 hxK
  have hbB : ∀ j : Fin 4, b j ∈ B := fun j => (hb_mem (b j)).mpr ⟨j, rfl⟩
  have hb_notK : ∀ j : Fin 4, b j ∉ K := fun j => (mem_sdiff.mp (mem_sdiff.mp (hbB j)).1).2
  have hinj := inj_ten_of_partition hvu.symm huK hvK huB hvB hKB hk_inj hb_inj
    (fun i => mem_image.mpr ⟨i, mem_univ i, rfl⟩) hbB
  exact pat24 H u v k b hinj huv_not
    (fun i => hK_iso i (b i) (hb_notK i))
    (fun i => Or.inl (fun h => hK_iso i u huK h.symm))
    (fun i => Or.inl (fun h => hK_iso i v hvK h.symm))
    (fun i j _ => Or.inr (Or.inl (hK_iso i (b j) (hb_notK j))))

/-! ### K_{2,2}-free consequence when Cases 1 and 2 fail -/

private def NoK22 (H : SimpleGraph (Fin 10)) : Prop :=
  ∀ x₁ x₂ y₁ y₂ : Fin 10,
    x₁ ≠ x₂ → y₁ ≠ y₂ → x₁ ≠ y₁ → x₁ ≠ y₂ → x₂ ≠ y₁ → x₂ ≠ y₂ →
    ¬ (H.Adj x₁ y₁ ∧ H.Adj x₁ y₂ ∧ H.Adj x₂ y₁ ∧ H.Adj x₂ y₂)

private lemma noK22_of_not_cases (H : SimpleGraph (Fin 10)) [DecidableRel H.Adj]
    (hno1 : ∀ u v : Fin 10, u ≠ v → ¬ H.Adj u v → (H.neighborFinset u ∩ H.neighborFinset v).card ≤ 1)
    (hno2 : ¬ ∃ k : Fin 4 → Fin 10, Injective k ∧ ∀ i j : Fin 4, i ≠ j → H.Adj (k i) (k j)) :
    NoK22 H := by
  intro x₁ x₂ y₁ y₂ hx hy h11 h12 h21 h22 ⟨a11, a12, a21, a22⟩
  have hx_adj : H.Adj x₁ x₂ := by
    by_contra hna
    have hsub : ({y₁, y₂} : Finset (Fin 10)) ⊆ H.neighborFinset x₁ ∩ H.neighborFinset x₂ := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rw [mem_inter, H.mem_neighborFinset, H.mem_neighborFinset]
      rcases hw with rfl | rfl
      · exact ⟨a11, a21⟩
      · exact ⟨a12, a22⟩
    have hle := card_le_card hsub
    rw [card_pair hy] at hle
    have := hno1 x₁ x₂ hx hna
    omega
  have hy_adj : H.Adj y₁ y₂ := by
    by_contra hna
    have hsub : ({x₁, x₂} : Finset (Fin 10)) ⊆ H.neighborFinset y₁ ∩ H.neighborFinset y₂ := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rw [mem_inter, H.mem_neighborFinset, H.mem_neighborFinset]
      rcases hw with rfl | rfl
      · exact ⟨a11.symm, a12.symm⟩
      · exact ⟨a21.symm, a22.symm⟩
    have hle := card_le_card hsub
    rw [card_pair hx] at hle
    have := hno1 y₁ y₂ hy hna
    omega
  apply hno2
  refine ⟨![x₁, x₂, y₁, y₂], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp at hij <;>
      first
      | rfl
      | exact absurd hij hx | exact absurd hij.symm hx
      | exact absurd hij hy | exact absurd hij.symm hy
      | exact absurd hij h11 | exact absurd hij.symm h11
      | exact absurd hij h12 | exact absurd hij.symm h12
      | exact absurd hij h21 | exact absurd hij.symm h21
      | exact absurd hij h22 | exact absurd hij.symm h22
  · intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp <;>
      first
      | exact absurd rfl hij
      | exact hx_adj | exact hx_adj.symm
      | exact hy_adj | exact hy_adj.symm
      | exact a11 | exact a11.symm
      | exact a12 | exact a12.symm
      | exact a21 | exact a21.symm
      | exact a22 | exact a22.symm

/-! ### Case 3a: K_{2,2}-free with two non-adjacent vertices having disjoint neighborhoods -/

private lemma case_disjoint (H : SimpleGraph (Fin 10)) [DecidableRel H.Adj]
    (hdeg : ∀ x, H.degree x ≤ 3) (hno : NoK22 H)
    (u v : Fin 10) (huv : u ≠ v) (hnot : ¬ H.Adj u v)
    (hdisj : Disjoint (H.neighborFinset u) (H.neighborFinset v)) :
    HasK6Minor Hᶜ := by
  classical
  let R : Finset (Fin 10) := Finset.univ \ {u, v}
  have hR_card : R.card = 8 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair huv]
  have hNuR : H.neighborFinset u ⊆ R := by
    intro x hx
    rw [H.mem_neighborFinset] at hx
    rw [mem_sdiff, mem_insert, mem_singleton, not_or]
    exact ⟨mem_univ x, (H.ne_of_adj hx).symm, fun h => hnot (h ▸ hx)⟩
  have hNvR : H.neighborFinset v ⊆ R := by
    intro x hx
    rw [H.mem_neighborFinset] at hx
    rw [mem_sdiff, mem_insert, mem_singleton, not_or]
    exact ⟨mem_univ x, fun h => hnot (h ▸ hx).symm, (H.ne_of_adj hx).symm⟩
  -- Extend N(u) inside R \ N(v) to a 4-element subset A
  have hNu_sub : H.neighborFinset u ⊆ R \ H.neighborFinset v :=
    subset_sdiff.mpr ⟨hNuR, hdisj⟩
  have hNu_le : (H.neighborFinset u).card ≤ 3 := by
    rw [H.card_neighborFinset_eq_degree]; exact hdeg u
  have hNv_le : (H.neighborFinset v).card ≤ 3 := by
    rw [H.card_neighborFinset_eq_degree]; exact hdeg v
  have hrem_card : 4 - (H.neighborFinset u).card ≤ ((R \ H.neighborFinset v) \ H.neighborFinset u).card := by
    rw [card_sdiff_of_subset hNu_sub, card_sdiff_of_subset hNvR, hR_card]
    omega
  obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq hrem_card
  let A : Finset (Fin 10) := H.neighborFinset u ∪ E
  have hE_disj_Nu : Disjoint (H.neighborFinset u) E :=
    Finset.disjoint_right.mpr fun x hxE hxNu => (mem_sdiff.mp (hE_sub hxE)).2 hxNu
  have hA_card : A.card = 4 := by
    rw [card_union_of_disjoint hE_disj_Nu, hE_card]; omega
  have hAR : A ⊆ R := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact hNuR h
    · exact (mem_sdiff.mp (mem_sdiff.mp (hE_sub h)).1).1
  have hA_disj_Nv : Disjoint A (H.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro x hxA hxNv
    rcases mem_union.mp hxA with h | h
    · exact Finset.disjoint_left.mp hdisj h hxNv
    · exact (mem_sdiff.mp (mem_sdiff.mp (hE_sub h)).1).2 hxNv
  let B : Finset (Fin 10) := R \ A
  have hB_card : B.card = 4 := by rw [card_sdiff_of_subset hAR, hR_card, hA_card]
  obtain ⟨a, ha_inj, ha_mem⟩ := enum_finset A hA_card
  obtain ⟨b, hb_inj, hb_mem⟩ := enum_finset B hB_card
  have haA : ∀ i : Fin 4, a i ∈ A := fun i => (ha_mem (a i)).mpr ⟨i, rfl⟩
  have hbB : ∀ j : Fin 4, b j ∈ B := fun j => (hb_mem (b j)).mpr ⟨j, rfl⟩
  have hAB : Disjoint A B := disjoint_sdiff
  have hab_ne : ∀ i j : Fin 4, a i ≠ b j := fun i j h =>
    Finset.disjoint_left.mp hAB (haA i) (h ▸ hbB j)
  -- Hall on K_{4,4} \ H[A, B] using Delta(H) <= 3 and NoK22
  let M : Fin 4 → Fin 4 → Prop := fun i j => ¬ H.Adj (a i) (b j)
  have hHall : ∀ s : Finset (Fin 4),
      s.card ≤ (s.biUnion (fun i => Finset.univ.filter (fun j => M i j))).card := by
    intro s
    set N := s.biUnion (fun i => Finset.univ.filter (fun j => M i j))
    have hs4 : s.card ≤ 4 := by
      calc s.card ≤ Fintype.card (Fin 4) := card_le_univ s
        _ = 4 := Fintype.card_fin 4
    by_contra hlt
    push Not at hlt
    have hall_adj : ∀ i ∈ s, ∀ j ∈ Finset.univ \ N, H.Adj (a i) (b j) := by
      intro i hi j hj
      by_contra hna
      have hjN : j ∈ N := mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ j, hna⟩⟩
      exact (mem_sdiff.mp hj).2 hjN
    by_cases hs1 : s.card = 1
    · obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < s.card)
      have hN0 : N.card = 0 := by omega
      have hNemp : N = ∅ := card_eq_zero.mp hN0
      have hadj_all : ∀ j : Fin 4, H.Adj (a i) (b j) := fun j =>
        hall_adj i hi j (by rw [hNemp]; simp)
      exact not_adj_of_three_neighbors H hdeg (hb_inj.ne (by decide : (0 : Fin 4) ≠ 1))
        (hb_inj.ne (by decide : (0 : Fin 4) ≠ 2)) (hb_inj.ne (by decide : (1 : Fin 4) ≠ 2))
        (hb_inj.ne (by decide : (3 : Fin 4) ≠ 0)) (hb_inj.ne (by decide : (3 : Fin 4) ≠ 1))
        (hb_inj.ne (by decide : (3 : Fin 4) ≠ 2))
        (hadj_all 0) (hadj_all 1) (hadj_all 2) (hadj_all 3)
    · by_cases hs4' : s.card = 4
      · have hs_univ : s = Finset.univ := eq_univ_of_card s (by rw [hs4', Fintype.card_fin])
        have hcomp_pos : 0 < (Finset.univ \ N).card := by
          rw [card_sdiff_of_subset (subset_univ N), card_univ, Fintype.card_fin]; omega
        obtain ⟨j, hj⟩ := card_pos.mp hcomp_pos
        have hadj_all : ∀ i : Fin 4, H.Adj (b j) (a i) := fun i =>
          (hall_adj i (hs_univ ▸ mem_univ i) j hj).symm
        exact not_adj_of_three_neighbors H hdeg (ha_inj.ne (by decide : (0 : Fin 4) ≠ 1))
          (ha_inj.ne (by decide : (0 : Fin 4) ≠ 2)) (ha_inj.ne (by decide : (1 : Fin 4) ≠ 2))
          (ha_inj.ne (by decide : (3 : Fin 4) ≠ 0)) (ha_inj.ne (by decide : (3 : Fin 4) ≠ 1))
          (ha_inj.ne (by decide : (3 : Fin 4) ≠ 2))
          (hadj_all 0) (hadj_all 1) (hadj_all 2) (hadj_all 3)
      · -- 2 <= s.card <= 3 and N.card < s.card <= 3 -> |(univ \ N)| >= 2 -> K_{2,2}!
        have hs_ge2 : 1 < s.card := by omega
        have hcomp_ge2 : 1 < (Finset.univ \ N).card := by
          rw [card_sdiff_of_subset (subset_univ N), card_univ, Fintype.card_fin]; omega
        obtain ⟨i1, hi1, i2, hi2, hi12⟩ := Finset.one_lt_card.mp hs_ge2
        obtain ⟨j1, hj1, j2, hj2, hj12⟩ := Finset.one_lt_card.mp hcomp_ge2
        exact hno (a i1) (a i2) (b j1) (b j2) (ha_inj.ne hi12) (hb_inj.ne hj12)
          (hab_ne i1 j1) (hab_ne i1 j2) (hab_ne i2 j1) (hab_ne i2 j2)
          ⟨hall_adj i1 hi1 j1 hj1, hall_adj i1 hi1 j2 hj2,
           hall_adj i2 hi2 j1 hj1, hall_adj i2 hi2 j2 hj2⟩
  obtain ⟨σ, hσ⟩ := hall_perm M hHall
  let b' : Fin 4 → Fin 10 := fun i => b (σ i)
  have hb'_inj : Injective b' := hb_inj.comp σ.injective
  have hb'B : ∀ i : Fin 4, b' i ∈ B := fun i => hbB (σ i)
  have huA : u ∉ A := fun h => by have := hAR h; simp [R] at this
  have hvA : v ∉ A := fun h => by have := hAR h; simp [R] at this
  have huB : u ∉ B := fun h => by have := (mem_sdiff.mp h).1; simp [R] at this
  have hvB : v ∉ B := fun h => by have := (mem_sdiff.mp h).1; simp [R] at this
  have hinj := inj_ten_of_partition huv huA hvA huB hvB hAB ha_inj hb'_inj haA hb'B
  refine pat24 H u v a b' hinj hnot hσ ?_ ?_ ?_
  · intro i
    refine Or.inr (fun hadj => ?_)
    have hmemA : b' i ∈ A := mem_union.mpr (Or.inl ((H.mem_neighborFinset u _).mpr hadj))
    exact (mem_sdiff.mp (hb'B i)).2 hmemA
  · intro i
    refine Or.inl (fun hadj => ?_)
    exact Finset.disjoint_left.mp hA_disj_Nv (haA i) ((H.mem_neighborFinset v _).mpr hadj)
  · intro i j hij
    by_contra hall; push Not at hall
    exact hno (a i) (b' i) (a j) (b' j)
      (hab_ne i (σ i)) (hab_ne j (σ j)) (ha_inj.ne hij) (hab_ne i (σ j))
      (hab_ne j (σ i)).symm (hb'_inj.ne hij)
      ⟨hall.1, hall.2.1, hall.2.2.1, hall.2.2.2⟩

/-! ### Case 3b: K_{2,2}-free with diameter <= 2 (hence 3-regular Moore graph on 10 vertices) -/

private lemma case_moore (H : SimpleGraph (Fin 10)) [DecidableRel H.Adj]
    (hdeg : ∀ x, H.degree x ≤ 3) (hno : NoK22 H)
    (hdiam : ∀ x y : Fin 10, x ≠ y → ¬ H.Adj x y →
      (H.neighborFinset x ∩ H.neighborFinset y).Nonempty) :
    HasK6Minor Hᶜ := by
  classical
  -- Step 1: Moore bound gives every vertex has degree 3
  have hreg : ∀ x : Fin 10, H.degree x = 3 := by
    intro x
    have hcov : (Finset.univ : Finset (Fin 10)) ⊆
        insert x (H.neighborFinset x ∪
          (H.neighborFinset x).biUnion (fun t => (H.neighborFinset t).erase x)) := by
      intro z _
      rw [mem_insert, mem_union, mem_biUnion]
      by_cases hzx : z = x
      · exact Or.inl hzx
      · by_cases hadj : H.Adj x z
        · exact Or.inr (Or.inl ((H.mem_neighborFinset x z).mpr hadj))
        · obtain ⟨t, ht⟩ := hdiam x z (Ne.symm hzx) hadj
          rw [mem_inter, H.mem_neighborFinset, H.mem_neighborFinset] at ht
          exact Or.inr (Or.inr ⟨t, (H.mem_neighborFinset x t).mpr ht.1,
            mem_erase.mpr ⟨hzx, (H.mem_neighborFinset t z).mpr ht.2.symm⟩⟩)
    have h1 : 10 ≤ (insert x (H.neighborFinset x ∪
        (H.neighborFinset x).biUnion (fun t => (H.neighborFinset t).erase x))).card := by
      have := card_le_card hcov
      rwa [card_univ, Fintype.card_fin] at this
    have h2 : (insert x (H.neighborFinset x ∪
        (H.neighborFinset x).biUnion (fun t => (H.neighborFinset t).erase x))).card ≤
        1 + (H.neighborFinset x).card +
          ∑ t ∈ H.neighborFinset x, ((H.neighborFinset t).erase x).card := by
      calc _ ≤ 1 + (H.neighborFinset x ∪
              (H.neighborFinset x).biUnion (fun t => (H.neighborFinset t).erase x)).card := by
            have := card_insert_le x (H.neighborFinset x ∪
              (H.neighborFinset x).biUnion (fun t => (H.neighborFinset t).erase x))
            omega
        _ ≤ 1 + ((H.neighborFinset x).card +
              ((H.neighborFinset x).biUnion (fun t => (H.neighborFinset t).erase x)).card) := by
            have := card_union_le (H.neighborFinset x)
              ((H.neighborFinset x).biUnion (fun t => (H.neighborFinset t).erase x))
            omega
        _ ≤ 1 + (H.neighborFinset x).card +
              ∑ t ∈ H.neighborFinset x, ((H.neighborFinset t).erase x).card := by
            have := card_biUnion_le (s := H.neighborFinset x)
              (t := fun t => (H.neighborFinset t).erase x)
            omega
    have h3 : ∑ t ∈ H.neighborFinset x, ((H.neighborFinset t).erase x).card ≤
        2 * (H.neighborFinset x).card := by
      calc ∑ t ∈ H.neighborFinset x, ((H.neighborFinset t).erase x).card
          ≤ ∑ _t ∈ H.neighborFinset x, 2 := by
            apply Finset.sum_le_sum
            intro t ht
            have hx_mem : x ∈ H.neighborFinset t :=
              (H.mem_neighborFinset t x).mpr ((H.mem_neighborFinset x t).mp ht).symm
            rw [card_erase_of_mem hx_mem, H.card_neighborFinset_eq_degree]
            have := hdeg t
            omega
        _ = 2 * (H.neighborFinset x).card := by rw [sum_const, smul_eq_mul]; ring
    rw [H.card_neighborFinset_eq_degree] at h2 h3
    have := hdeg x
    omega
  -- Step 2: Pick non-adjacent u, v and unique common neighbor w
  let u : Fin 10 := 0
  have hnon_u : 0 < (Finset.univ \ insert u (H.neighborFinset u)).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem (H.notMem_neighborFinset_self u), H.card_neighborFinset_eq_degree,
      hreg u]
    omega
  obtain ⟨v, hv⟩ := card_pos.mp hnon_u
  rw [mem_sdiff, mem_insert, H.mem_neighborFinset, not_or] at hv
  have huv : u ≠ v := Ne.symm hv.2.1
  have huv_not : ¬ H.Adj u v := hv.2.2
  obtain ⟨w, hw⟩ := hdiam u v huv huv_not
  rw [mem_inter, H.mem_neighborFinset, H.mem_neighborFinset] at hw
  obtain ⟨huw, hvw⟩ := hw
  -- Unique common neighbor: N(u) ∩ N(v) = {w}
  have hdisj_uv : Disjoint ((H.neighborFinset u).erase w) ((H.neighborFinset v).erase w) := by
    rw [Finset.disjoint_left]
    intro x hxu hxv
    rw [mem_erase, H.mem_neighborFinset] at hxu hxv
    exact hno u v w x huv hxu.1.symm (H.ne_of_adj huw) (H.ne_of_adj hxu.2)
      (H.ne_of_adj hvw) (H.ne_of_adj hxv.2) ⟨huw, hxu.2, hvw, hxv.2⟩
  have hNu_w_card : ((H.neighborFinset u).erase w).card = 2 := by
    rw [card_erase_of_mem ((H.mem_neighborFinset u w).mpr huw),
      H.card_neighborFinset_eq_degree, hreg u]
  have hNv_w_card : ((H.neighborFinset v).erase w).card = 2 := by
    rw [card_erase_of_mem ((H.mem_neighborFinset v w).mpr hvw),
      H.card_neighborFinset_eq_degree, hreg v]
  obtain ⟨u1, hu1, u2, hu2, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((H.neighborFinset u).erase w).card)
  obtain ⟨v1, hv1, v2, hv2, hv12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((H.neighborFinset v).erase w).card)
  have hNu_eq : (H.neighborFinset u).erase w = {u1, u2} := by
    symm
    apply eq_of_subset_of_card_le
    · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    · rw [hNu_w_card, card_pair hu12]
  have hNv_eq : (H.neighborFinset v).erase w = {v1, v2} := by
    symm
    apply eq_of_subset_of_card_le
    · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    · rw [hNv_w_card, card_pair hv12]
  rw [mem_erase, H.mem_neighborFinset] at hu1 hu2 hv1 hv2
  -- Let T7 = {u, v, w, u1, u2, v1, v2} and Z = univ \ T7 (size 3)
  let T7 : Finset (Fin 10) := insert u (insert v (H.neighborFinset u ∪ H.neighborFinset v))
  have hT7_card : T7.card = 7 := by
    have hiu := Finset.card_union_add_card_inter (H.neighborFinset u) (H.neighborFinset v)
    have hinter : (H.neighborFinset u ∩ H.neighborFinset v).card = 1 := by
      have heq : H.neighborFinset u ∩ H.neighborFinset v = {w} := by
        ext x
        simp only [mem_inter, mem_singleton, H.mem_neighborFinset]
        constructor
        · rintro ⟨h1, h2⟩
          by_contra hxw
          have := Finset.disjoint_left.mp hdisj_uv
            (mem_erase.mpr ⟨hxw, (H.mem_neighborFinset u x).mpr h1⟩)
            (mem_erase.mpr ⟨hxw, (H.mem_neighborFinset v x).mpr h2⟩)
          exact this
        · rintro rfl; exact ⟨huw, hvw⟩
      rw [heq, card_singleton]
    have hdu : (H.neighborFinset u).card = 3 := by rw [H.card_neighborFinset_eq_degree]; exact hreg u
    have hdv : (H.neighborFinset v).card = 3 := by rw [H.card_neighborFinset_eq_degree]; exact hreg v
    have hu_not : u ∉ insert v (H.neighborFinset u ∪ H.neighborFinset v) := by
      simp only [mem_insert, mem_union, H.mem_neighborFinset, not_or]
      exact ⟨huv, H.loopless.irrefl u, fun h => huv_not h.symm⟩
    have hv_not : v ∉ H.neighborFinset u ∪ H.neighborFinset v := by
      simp only [mem_union, H.mem_neighborFinset, not_or]
      exact ⟨huv_not, H.loopless.irrefl v⟩
    rw [card_insert_of_notMem hu_not, card_insert_of_notMem hv_not]
    omega
  let Z : Finset (Fin 10) := Finset.univ \ T7
  have hZ_card : Z.card = 3 := by rw [card_sdiff_of_subset (subset_univ T7), card_univ, Fintype.card_fin, hT7_card]
  -- w is adjacent to u and v (∉ Z), so w has <= 1 neighbor in Z; pick y ∈ Z with ¬ H.Adj w y
  have hwZ_pos : 0 < (Z \ H.neighborFinset w).card := by
    have hle1 : (Z ∩ H.neighborFinset w).card ≤ 1 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨y1, hy1, y2, hy2, hy12⟩ := Finset.one_lt_card.mp hgt
      rw [mem_inter, H.mem_neighborFinset] at hy1 hy2
      have hy1_not : y1 ∉ T7 := (mem_sdiff.mp hy1.1).2
      have hy2_not : y2 ∉ T7 := (mem_sdiff.mp hy2.1).2
      have hu_in : u ∈ T7 := mem_insert_self _ _
      have hv_in : v ∈ T7 := mem_insert_of_mem (mem_insert_self _ _)
      exact not_adj_of_three_neighbors H hdeg huv
        (fun h => by rw [← h] at hy1_not; exact hy1_not hu_in)
        (fun h => by rw [← h] at hy1_not; exact hy1_not hv_in)
        (fun h => by rw [h] at hy2_not; exact hy2_not hu_in)
        (fun h => by rw [h] at hy2_not; exact hy2_not hv_in)
        hy12.symm huw.symm hvw.symm hy1.2 hy2.2
    have hsplit := card_sdiff_add_card_inter Z (H.neighborFinset w)
    omega
  obtain ⟨y, hy⟩ := card_pos.mp hwZ_pos
  rw [mem_sdiff, H.mem_neighborFinset] at hy
  obtain ⟨hyZ, hwy_not⟩ := hy
  have hZy_card : (Z.erase y).card = 2 := by rw [card_erase_of_mem hyZ, hZ_card]
  obtain ⟨z1, hz1, z2, hz2, hz12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Z.erase y).card)
  rw [mem_erase] at hz1 hz2
  -- Define A' = {u1, u2, z1}, B' = {v1, v2, z2}
  let a' : Fin 3 → Fin 10 := ![u1, u2, z1]
  let b' : Fin 3 → Fin 10 := ![v1, v2, z2]
  -- Membership and distinctness facts
  have hu1_in : u1 ∈ T7 := mem_insert_of_mem (mem_insert_of_mem (mem_union.mpr (Or.inl ((H.mem_neighborFinset u u1).mpr hu1.2))))
  have hu2_in : u2 ∈ T7 := mem_insert_of_mem (mem_insert_of_mem (mem_union.mpr (Or.inl ((H.mem_neighborFinset u u2).mpr hu2.2))))
  have hv1_in : v1 ∈ T7 := mem_insert_of_mem (mem_insert_of_mem (mem_union.mpr (Or.inr ((H.mem_neighborFinset v v1).mpr hv1.2))))
  have hv2_in : v2 ∈ T7 := mem_insert_of_mem (mem_insert_of_mem (mem_union.mpr (Or.inr ((H.mem_neighborFinset v v2).mpr hv2.2))))
  have hw_in : w ∈ T7 := mem_insert_of_mem (mem_insert_of_mem (mem_union.mpr (Or.inl ((H.mem_neighborFinset u w).mpr huw))))
  have hu_in : u ∈ T7 := mem_insert_self _ _
  have hv_in : v ∈ T7 := mem_insert_of_mem (mem_insert_self _ _)
  have hz1_not : z1 ∉ T7 := (mem_sdiff.mp hz1.2).2
  have hz2_not : z2 ∉ T7 := (mem_sdiff.mp hz2.2).2
  have hy_not : y ∉ T7 := (mem_sdiff.mp hyZ).2
  have huv_disj_pt : ∀ x ∈ ({u1, u2} : Finset (Fin 10)), ∀ t ∈ ({v1, v2} : Finset (Fin 10)), x ≠ t := by
    intro x hx t ht h
    subst h
    rw [← hNu_eq] at hx
    rw [← hNv_eq] at ht
    exact Finset.disjoint_left.mp hdisj_uv hx ht
  have hu1_ne_z1 : u1 ≠ z1 := fun h => by rw [← h] at hz1_not; exact hz1_not hu1_in
  have hu2_ne_z1 : u2 ≠ z1 := fun h => by rw [← h] at hz1_not; exact hz1_not hu2_in
  have hw_ne_z1 : w ≠ z1 := fun h => by rw [← h] at hz1_not; exact hz1_not hw_in
  have hv1_ne_z2 : v1 ≠ z2 := fun h => by rw [← h] at hz2_not; exact hz2_not hv1_in
  have hv2_ne_z2 : v2 ≠ z2 := fun h => by rw [← h] at hz2_not; exact hz2_not hv2_in
  have ha'_inj : Injective a' := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [a'] at hij <;>
      first
      | rfl
      | exact absurd hij hu12 | exact absurd hij.symm hu12
      | exact absurd hij hu1_ne_z1 | exact absurd hij.symm hu1_ne_z1
      | exact absurd hij hu2_ne_z1 | exact absurd hij.symm hu2_ne_z1
  have hb'_inj : Injective b' := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [b'] at hij <;>
      first
      | rfl
      | exact absurd hij hv12 | exact absurd hij.symm hv12
      | exact absurd hij hv1_ne_z2 | exact absurd hij.symm hv1_ne_z2
      | exact absurd hij hv2_ne_z2 | exact absurd hij.symm hv2_ne_z2
  have hab'_ne : ∀ i j : Fin 3, a' i ≠ b' j := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp [a', b']
    · exact huv_disj_pt u1 (by simp) v1 (by simp)
    · exact huv_disj_pt u1 (by simp) v2 (by simp)
    · exact fun h => hz2_not (h ▸ hu1_in)
    · exact huv_disj_pt u2 (by simp) v1 (by simp)
    · exact huv_disj_pt u2 (by simp) v2 (by simp)
    · exact fun h => hz2_not (h ▸ hu2_in)
    · exact fun h => hz1_not (h.symm ▸ hv1_in)
    · exact fun h => hz1_not (h.symm ▸ hv2_in)
    · exact hz12
  -- Hall on K_{3,3} \ H[a', b']
  let M' : Fin 3 → Fin 3 → Prop := fun i j => ¬ H.Adj (a' i) (b' j)
  have hHall3 : ∀ s : Finset (Fin 3),
      s.card ≤ (s.biUnion (fun i => Finset.univ.filter (fun j => M' i j))).card := by
    intro s
    set N := s.biUnion (fun i => Finset.univ.filter (fun j => M' i j))
    have hs3 : s.card ≤ 3 := by
      calc s.card ≤ Fintype.card (Fin 3) := card_le_univ s
        _ = 3 := Fintype.card_fin 3
    by_contra hlt
    push Not at hlt
    have hall_adj : ∀ i ∈ s, ∀ j ∈ Finset.univ \ N, H.Adj (a' i) (b' j) := by
      intro i hi j hj
      by_contra hna
      have hjN : j ∈ N := mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ j, hna⟩⟩
      exact (mem_sdiff.mp hj).2 hjN
    by_cases hs1 : s.card = 1
    · obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < s.card)
      have hNemp : N = ∅ := card_eq_zero.mp (by omega)
      have hadj_all : ∀ j : Fin 3, H.Adj (a' i) (b' j) := fun j =>
        hall_adj i hi j (by rw [hNemp]; simp)
      fin_cases i
      · -- u1 is adjacent to u, v1, v2, z2 -> 4 neighbors!
        exact not_adj_of_three_neighbors H hdeg (fun h => huv_not (h ▸ hv1.2).symm)
          (fun h => huv_not (h ▸ hv2.2).symm) hv12
          (fun h => by dsimp [b'] at h; rw [h] at hz2_not; exact hz2_not hu_in)
          (fun h => by dsimp [b'] at h; rw [h] at hz2_not; exact hz2_not hv1_in)
          (fun h => by dsimp [b'] at h; rw [h] at hz2_not; exact hz2_not hv2_in)
          hu1.2.symm (hadj_all 0) (hadj_all 1) (hadj_all 2)
      · -- u2 is adjacent to u, v1, v2, z2 -> 4 neighbors!
        exact not_adj_of_three_neighbors H hdeg (fun h => huv_not (h ▸ hv1.2).symm)
          (fun h => huv_not (h ▸ hv2.2).symm) hv12
          (fun h => by dsimp [b'] at h; rw [h] at hz2_not; exact hz2_not hu_in)
          (fun h => by dsimp [b'] at h; rw [h] at hz2_not; exact hz2_not hv1_in)
          (fun h => by dsimp [b'] at h; rw [h] at hz2_not; exact hz2_not hv2_in)
          hu2.2.symm (hadj_all 0) (hadj_all 1) (hadj_all 2)
      · -- z1 and v are both adjacent to v1 and v2 -> K_{2,2}!
        exact hno z1 v v1 v2 (fun h => by rw [h] at hz1_not; exact hz1_not hv_in) hv12
          (fun h => by rw [h] at hz1_not; exact hz1_not hv1_in)
          (fun h => by rw [h] at hz1_not; exact hz1_not hv2_in)
          (H.ne_of_adj hv1.2) (H.ne_of_adj hv2.2)
          ⟨hadj_all 0, hadj_all 1, hv1.2, hv2.2⟩
    · by_cases hs2 : s.card = 2
      · have hcomp_ge2 : 1 < (Finset.univ \ N).card := by
          rw [card_sdiff_of_subset (subset_univ N), card_univ, Fintype.card_fin]; omega
        obtain ⟨i1, hi1, i2, hi2, hi12⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
        obtain ⟨j1, hj1, j2, hj2, hj12⟩ := Finset.one_lt_card.mp hcomp_ge2
        exact hno (a' i1) (a' i2) (b' j1) (b' j2) (ha'_inj.ne hi12) (hb'_inj.ne hj12)
          (hab'_ne i1 j1) (hab'_ne i1 j2) (hab'_ne i2 j1) (hab'_ne i2 j2)
          ⟨hall_adj i1 hi1 j1 hj1, hall_adj i1 hi1 j2 hj2,
           hall_adj i2 hi2 j1 hj1, hall_adj i2 hi2 j2 hj2⟩
      · -- s.card = 3: some b' j is adjacent to u1, u2 (and so is u) -> K_{2,2}!
        have hs_univ : s = Finset.univ := eq_univ_of_card s (by rw [Fintype.card_fin]; omega)
        have hcomp_pos : 0 < (Finset.univ \ N).card := by
          rw [card_sdiff_of_subset (subset_univ N), card_univ, Fintype.card_fin]; omega
        obtain ⟨j, hj⟩ := card_pos.mp hcomp_pos
        have h0 : H.Adj (b' j) u1 := (hall_adj 0 (hs_univ ▸ mem_univ 0) j hj).symm
        have h1 : H.Adj (b' j) u2 := (hall_adj 1 (hs_univ ▸ mem_univ 1) j hj).symm
        have hbu_ne : b' j ≠ u := by
          fin_cases j <;> dsimp [b']
          · exact fun h => huv_not (h ▸ hv1.2).symm
          · exact fun h => huv_not (h ▸ hv2.2).symm
          · exact fun h => hz2_not (h.symm ▸ hu_in)
        exact hno (b' j) u u1 u2 hbu_ne hu12 (hab'_ne 0 j).symm (hab'_ne 1 j).symm
          (H.ne_of_adj hu1.2) (H.ne_of_adj hu2.2) ⟨h0, h1, hu1.2, hu2.2⟩
  obtain ⟨σ, hσ⟩ := hall_perm M' hHall3
  -- Assemble full 4 pairs: (w, y) and (a' i, b' (σ i))
  let a : Fin 4 → Fin 10 := ![w, u1, u2, z1]
  let b : Fin 4 → Fin 10 := ![y, b' (σ 0), b' (σ 1), b' (σ 2)]
  let A : Finset (Fin 10) := {w, u1, u2, z1}
  let B : Finset (Fin 10) := {y, v1, v2, z2}
  have ha_inj : Injective a := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [a] at hij <;>
      first
      | rfl
      | exact absurd hij hu1.1.symm | exact absurd hij.symm hu1.1.symm
      | exact absurd hij hu2.1.symm | exact absurd hij.symm hu2.1.symm
      | exact absurd hij hu12 | exact absurd hij.symm hu12
      | exact absurd hij hw_ne_z1 | exact absurd hij.symm hw_ne_z1
      | exact absurd hij hu1_ne_z1 | exact absurd hij.symm hu1_ne_z1
      | exact absurd hij hu2_ne_z1 | exact absurd hij.symm hu2_ne_z1
  have hb_inj : Injective b := by
    have hy_ne_b' : ∀ k : Fin 3, y ≠ b' k := by
      intro k
      fin_cases k <;> dsimp [b']
      · exact fun h => hy_not (h.symm ▸ hv1_in)
      · exact fun h => hy_not (h.symm ▸ hv2_in)
      · exact hz2.1.symm
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [b] at hij <;>
      first
      | rfl
      | exact absurd hij (hy_ne_b' _) | exact absurd hij.symm (hy_ne_b' _)
      | exact absurd (σ.injective (hb'_inj hij)) (by decide)
  have huA : u ∉ A := by
    simp only [A, mem_insert, mem_singleton, not_or]
    exact ⟨H.ne_of_adj huw, H.ne_of_adj hu1.2, H.ne_of_adj hu2.2, fun h => hz1_not (h ▸ hu_in)⟩
  have hvA : v ∉ A := by
    simp only [A, mem_insert, mem_singleton, not_or]
    refine ⟨H.ne_of_adj hvw, fun h => huv_not (h ▸ hu1.2), fun h => huv_not (h ▸ hu2.2),
      fun h => hz1_not (h ▸ hv_in)⟩
  have huB : u ∉ B := by
    simp only [B, mem_insert, mem_singleton, not_or]
    refine ⟨fun h => hy_not (h ▸ hu_in), fun h => huv_not (h ▸ hv1.2).symm,
      fun h => huv_not (h ▸ hv2.2).symm, fun h => hz2_not (h ▸ hu_in)⟩
  have hvB : v ∉ B := by
    simp only [B, mem_insert, mem_singleton, not_or]
    exact ⟨fun h => hy_not (h ▸ hv_in), H.ne_of_adj hv1.2, H.ne_of_adj hv2.2,
      fun h => hz2_not (h ▸ hv_in)⟩
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, B, mem_insert, mem_singleton] at hxA hxB
    rcases hxA with hA | hA | hA | hA <;> rcases hxB with hB | hB | hB | hB <;> rw [hA] at hB
    · exact hy_not (hB ▸ hw_in)
    · exact hv1.1 hB.symm
    · exact hv2.1 hB.symm
    · exact hz2_not (hB ▸ hw_in)
    · exact hy_not (hB ▸ hu1_in)
    · exact huv_disj_pt u1 (by simp) v1 (by simp) hB
    · exact huv_disj_pt u1 (by simp) v2 (by simp) hB
    · exact hz2_not (hB ▸ hu1_in)
    · exact hy_not (hB ▸ hu2_in)
    · exact huv_disj_pt u2 (by simp) v1 (by simp) hB
    · exact huv_disj_pt u2 (by simp) v2 (by simp) hB
    · exact hz2_not (hB ▸ hu2_in)
    · exact hz1.1 hB
    · exact hz1_not (hB ▸ hv1_in)
    · exact hz1_not (hB ▸ hv2_in)
    · exact hz12 hB
  have haA : ∀ i : Fin 4, a i ∈ A := by intro i; fin_cases i <;> simp [a, A]
  have hb'B_mem : ∀ k : Fin 3, b' k ∈ B := by intro k; fin_cases k <;> simp [b', B]
  have hbB : ∀ i : Fin 4, b i ∈ B := by
    intro i; fin_cases i
    · simp [b, B]
    · exact hb'B_mem (σ 0)
    · exact hb'B_mem (σ 1)
    · exact hb'B_mem (σ 2)
  have hab_ne : ∀ i j : Fin 4, a i ≠ b j := fun i j h =>
    Finset.disjoint_left.mp hAB (haA i) (h ▸ hbB j)
  have hinj := inj_ten_of_partition huv huA hvA huB hvB hAB ha_inj hb_inj haA hbB
  have hnot_u_B : ∀ x ∈ B, ¬ H.Adj u x := by
    intro x hxB hadj
    have hxNu : x ∈ H.neighborFinset u := (H.mem_neighborFinset u x).mpr hadj
    have hx_in_A : x = w ∨ x = u1 ∨ x = u2 := by
      by_cases hxw : x = w
      · exact Or.inl hxw
      · have : x ∈ ({u1, u2} : Finset (Fin 10)) := by
          rw [← hNu_eq]; exact mem_erase.mpr ⟨hxw, hxNu⟩
        simp only [mem_insert, mem_singleton] at this
        exact Or.inr this
    have hxA : x ∈ A := by
      rcases hx_in_A with rfl | rfl | rfl <;> simp [A]
    exact Finset.disjoint_left.mp hAB hxA hxB
  have hnot_v_A_tail : ∀ i : Fin 4, i ≠ 0 → ¬ H.Adj v (a i) := by
    intro i hi0 hadj
    have hxNv : a i ∈ H.neighborFinset v := (H.mem_neighborFinset v _).mpr hadj
    have hne_w : a i ≠ w := fun h => hi0 (ha_inj h)
    have : a i ∈ ({v1, v2} : Finset (Fin 10)) := by
      rw [← hNv_eq]; exact mem_erase.mpr ⟨hne_w, hxNv⟩
    have hxB : a i ∈ B := by
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h <;> simp [B, h]
    exact Finset.disjoint_left.mp hAB (haA i) hxB
  have hnot_v_y : ¬ H.Adj v y := fun hadj =>
    hy_not (mem_insert_of_mem (mem_insert_of_mem (mem_union.mpr (Or.inr ((H.mem_neighborFinset v y).mpr hadj)))))
  refine pat24 H u v a b hinj huv_not ?_ (fun i => Or.inr (hnot_u_B (b i) (hbB i))) ?_ ?_
  · intro i
    fin_cases i
    · exact hwy_not
    · exact hσ 0
    · exact hσ 1
    · exact hσ 2
  · intro i
    fin_cases i
    · exact Or.inr hnot_v_y
    · exact Or.inl (hnot_v_A_tail 1 (by decide))
    · exact Or.inl (hnot_v_A_tail 2 (by decide))
    · exact Or.inl (hnot_v_A_tail 3 (by decide))
  · intro i j hij
    by_contra hall; push Not at hall
    exact hno (a i) (b i) (a j) (b j)
      (hab_ne i i) (hab_ne j j) (ha_inj.ne hij) (hab_ne i j)
      (hab_ne j i).symm (hb_inj.ne hij)
      ⟨hall.1, hall.2.1, hall.2.2.1, hall.2.2.2⟩

/-! ### Putting the 4 cases together -/

open Classical in
private lemma subcubic_fin10_hasK6Minor (H₀ : SimpleGraph (Fin 10))
    (hdeg₀ : ∀ x, H₀.degree x ≤ 3) : HasK6Minor H₀ᶜ := by
  obtain ⟨H, hle, hdegH, hmaxH⟩ := exists_maximal_subcubic_aux (Fintype.card (Sym2 (Fin 10))) H₀
    (Nat.sub_le _ _) hdeg₀
  have hcompl_le : Hᶜ ≤ H₀ᶜ := fun x y ⟨hne, hna⟩ => ⟨hne, fun h => hna (hle h)⟩
  apply hasK6Minor_mono hcompl_le
  have hdeg : ∀ x, H.degree x ≤ 3 := hdegH
  have hmax : ∀ u v, u ≠ v → ¬ H.Adj u v → H.degree u = 3 ∨ H.degree v = 3 := hmaxH
  by_cases hc1 : ∃ u v : Fin 10, u ≠ v ∧ ¬ H.Adj u v ∧
      2 ≤ (H.neighborFinset u ∩ H.neighborFinset v).card
  · obtain ⟨u, v, huv, hnot, hcom⟩ := hc1
    exact case_common2 H hdeg hmax u v huv hnot hcom
  · push Not at hc1
    by_cases hc2 : ∃ k : Fin 4 → Fin 10, Injective k ∧ ∀ i j : Fin 4, i ≠ j → H.Adj (k i) (k j)
    · obtain ⟨k, hk_inj, hk_adj⟩ := hc2
      exact case_k4 H hdeg k hk_inj hk_adj
    · have hno : NoK22 H := noK22_of_not_cases H (fun u v huv hnot => Nat.lt_succ_iff.mp (hc1 u v huv hnot)) hc2
      by_cases hc3 : ∃ u v : Fin 10, u ≠ v ∧ ¬ H.Adj u v ∧
          Disjoint (H.neighborFinset u) (H.neighborFinset v)
      · obtain ⟨u, v, huv, hnot, hdisj⟩ := hc3
        exact case_disjoint H hdeg hno u v huv hnot hdisj
      · push Not at hc3
        refine case_moore H hdeg hno (fun x y hxy hnot => ?_)
        have hnd := hc3 x y hxy hnot
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨t, ht1, ht2⟩ := hnd
        exact ⟨t, mem_inter.mpr ⟨ht1, ht2⟩⟩

open Classical in
private lemma card_ten_hasK6Minor {V : Type} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V = 10) (h6 : IsKConnected G 6) : HasK6Minor G := by
  let e : Fin 10 ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  let G₀ : SimpleGraph (Fin 10) := G.comap e
  apply hasK6Minor_of_comap G e
  have hdegG₀ : ∀ x : Fin 10, 6 ≤ G₀.degree x := by
    intro x
    have hdeg_ex : 6 ≤ G.degree (e x) := isKConnected_le_degree G h6 (e x)
    have hmap : (G₀.neighborFinset x).map e.toEmbedding = G.neighborFinset (e x) := by
      ext y
      simp only [mem_map, SimpleGraph.mem_neighborFinset, Equiv.toEmbedding_apply, G₀]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact hz
      · intro hy; exact ⟨e.symm y, by simpa using hy, e.apply_symm_apply y⟩
    rw [← G₀.card_neighborFinset_eq_degree, ← Finset.card_map e.toEmbedding, hmap,
      G.card_neighborFinset_eq_degree]
    exact hdeg_ex
  have hdegH₀ : ∀ x : Fin 10, G₀ᶜ.degree x ≤ 3 := by
    intro x
    rw [← G₀ᶜ.card_neighborFinset_eq_degree]
    have hdisj : Disjoint (G₀ᶜ.neighborFinset x) (G₀.neighborFinset x) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rw [SimpleGraph.mem_neighborFinset] at hy1 hy2
      exact hy1.2 hy2
    have hsub : G₀ᶜ.neighborFinset x ∪ G₀.neighborFinset x ⊆ Finset.univ.erase x := by
      intro y hy
      rw [mem_erase]
      refine ⟨?_, mem_univ y⟩
      rcases mem_union.mp hy with h | h
      · rw [SimpleGraph.mem_neighborFinset] at h; exact h.1.symm
      · rw [SimpleGraph.mem_neighborFinset] at h; exact (G₀.ne_of_adj h).symm
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_erase_of_mem (mem_univ x), card_univ,
      Fintype.card_fin, G₀.card_neighborFinset_eq_degree] at hle
    have := hdegG₀ x
    omega
  have hK6 := subcubic_fin10_hasK6Minor G₀ᶜ (fun x => by convert hdegH₀ x)
  rwa [compl_compl] at hK6

end OMA.P_opg_jorgensens_conjecture_R1_H2_R1_H1

theorem OMA.solution : OMA.R_opg_jorgensens_conjecture_R1_H2_R1.H1 := by
  intro V _ G hcard h6 hnoK6
  exact absurd (OMA.P_opg_jorgensens_conjecture_R1_H2_R1_H1.card_ten_hasK6Minor G hcard h6) hnoK6
