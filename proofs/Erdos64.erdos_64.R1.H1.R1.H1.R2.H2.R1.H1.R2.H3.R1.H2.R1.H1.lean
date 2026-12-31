import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R2_H3_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/71d2e1c8e9cad7f98543575ef1028afa1da9631c/proofs/Erdos64.erdos_64.R1.H1.R1.H1.R2.H2.R1.H1.R2.H3.R1.H2.R1.H1.lean

/-!
A 3-regular C4-free graph on 10 vertices cannot have a vertex r avoiding
both 3-cycles and 6-cycles: BFS from r partitions V into {r}, {u1,u2,u3},
and three disjoint pairs S1, S2, S3, and any y in S1 has two neighbors in
S1 union S2 union S3, forcing either a 6-cycle through r or a 4-cycle.
-/

namespace OMA.Erdos64Cubic10

open SimpleGraph Finset

-- On a cycle, preserving successor edges suffices for both orientations.
private def cyclicCopy {V : Type} {G : SimpleGraph V} {n : ℕ}
    (f : Fin (n + 2) → V) (inj : Function.Injective f)
    (step : ∀ i, G.Adj (f i) (f (i+1))) : (cycleGraph (n + 2)).Copy G :=
  ⟨⟨f, by
    intro i j h
    rcases cycleGraph_adj.mp h with h | h
    · exact (sub_eq_iff_eq_add'.mp h) ▸ (step j).symm
    · exact (sub_eq_iff_eq_add'.mp h) ▸ step i⟩, inj⟩

end OMA.Erdos64Cubic10

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R2_H3_R1_H2_R1.H1 := by
  classical
  intro V G _ _ r hcard _ hdeg _ hno36 hnoC4 _ _ _ _
  exfalso
  have hno3 : ∀ a b : V, G.Adj r a → G.Adj r b → ¬ G.Adj a b := by
    intro a b hra hrb hab
    have nd : ([r,a,b] : List V).Nodup := by simp [hra.ne, hrb.ne, hab.ne]
    let c := OMA.Erdos64Cubic10.cyclicCopy (G := G) (n := 1) ([r,a,b] : List V).get
      (List.nodup_iff_injective_get.mp nd) (by
        intro i
        fin_cases i
        · exact hra
        · exact hab
        · exact hrb.symm)
    exact hno36 3 (Or.inl rfl) c ⟨0, rfl⟩
  have hno2 : ∀ a b : V, a ≠ b → ∀ x y : V, x ≠ y →
      G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → False := by
    intro a b hab x y hxy hax hbx hay hby
    have nd : ([a,x,b,y] : List V).Nodup := by
      simp [hax.ne, hab, hay.ne, hbx.ne.symm, hxy, hby.ne]
    apply hnoC4
    refine ⟨OMA.Erdos64Cubic10.cyclicCopy (n := 2) ([a,x,b,y] : List V).get
      (List.nodup_iff_injective_get.mp nd) ?_⟩
    intro i
    fin_cases i
    · exact hax
    · exact hbx.symm
    · exact hby
    · exact hay.symm
  have hdr : (G.neighborFinset r).card = 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg r
  obtain ⟨u1, u2, u3, hu12, hu13, hu23, hNr⟩ := Finset.card_eq_three.mp hdr
  have hru1 : G.Adj r u1 := by
    have : u1 ∈ G.neighborFinset r := by rw [hNr]; simp
    simpa [SimpleGraph.mem_neighborFinset] using this
  have hru2 : G.Adj r u2 := by
    have : u2 ∈ G.neighborFinset r := by rw [hNr]; simp
    simpa [SimpleGraph.mem_neighborFinset] using this
  have hru3 : G.Adj r u3 := by
    have : u3 ∈ G.neighborFinset r := by rw [hNr]; simp
    simpa [SimpleGraph.mem_neighborFinset] using this
  let S1 : Finset V := (G.neighborFinset u1).erase r
  let S2 : Finset V := (G.neighborFinset u2).erase r
  let S3 : Finset V := (G.neighborFinset u3).erase r
  have hS_card : ∀ u : V, G.Adj r u → ((G.neighborFinset u).erase r).card = 2 := by
    intro u hru
    have hmem : r ∈ G.neighborFinset u := by simpa [SimpleGraph.mem_neighborFinset] using hru.symm
    rw [Finset.card_erase_of_mem hmem, SimpleGraph.card_neighborFinset_eq_degree, hdeg u]
  have hS1_c : S1.card = 2 := hS_card u1 hru1
  have hS2_c : S2.card = 2 := hS_card u2 hru2
  have hS3_c : S3.card = 2 := hS_card u3 hru3
  have hS_not_u : ∀ a b : V, G.Adj r a → G.Adj r b → b ∉ (G.neighborFinset a).erase r := by
    intro a b hra hrb hmem
    have hab : G.Adj a b := by
      simpa [SimpleGraph.mem_neighborFinset] using Finset.mem_of_mem_erase hmem
    exact hno3 a b hra hrb hab
  have hS_disj : ∀ a b : V, a ≠ b → G.Adj r a → G.Adj r b →
      Disjoint ((G.neighborFinset a).erase r) ((G.neighborFinset b).erase r) := by
    intro a b hab hra hrb
    rw [Finset.disjoint_left]
    intro x hxa hxb
    have hxr : x ≠ r := Finset.ne_of_mem_erase hxa
    have hax : G.Adj a x := by simpa [SimpleGraph.mem_neighborFinset] using Finset.mem_of_mem_erase hxa
    have hbx : G.Adj b x := by simpa [SimpleGraph.mem_neighborFinset] using Finset.mem_of_mem_erase hxb
    exact hno2 a b hab r x hxr.symm hra.symm hrb.symm hax hbx
  have hd12 : Disjoint S1 S2 := hS_disj u1 u2 hu12 hru1 hru2
  have hd13 : Disjoint S1 S3 := hS_disj u1 u3 hu13 hru1 hru3
  have hd23 : Disjoint S2 S3 := hS_disj u2 u3 hu23 hru2 hru3
  let T0 : Finset V := {r, u1, u2, u3}
  have hr1 : r ≠ u1 := G.ne_of_adj hru1
  have hr2 : r ≠ u2 := G.ne_of_adj hru2
  have hr3 : r ≠ u3 := G.ne_of_adj hru3
  have hT0_card : T0.card = 4 := by simp [T0, hr1, hr2, hr3, hu12, hu13, hu23]
  have hT0_disj : ∀ u, G.Adj r u → Disjoint T0 ((G.neighborFinset u).erase r) := by
    intro u hru
    rw [Finset.disjoint_left]
    intro x hxT hxS
    simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hxT
    rcases hxT with hxr | hxu1 | hxu2 | hxu3
    · rw [hxr] at hxS; exact Finset.notMem_erase r _ hxS
    · rw [hxu1] at hxS; exact hS_not_u u u1 hru hru1 hxS
    · rw [hxu2] at hxS; exact hS_not_u u u2 hru hru2 hxS
    · rw [hxu3] at hxS; exact hS_not_u u u3 hru hru3 hxS
  let W : Finset V := S1 ∪ (S2 ∪ S3)
  have hdTW : Disjoint T0 W :=
    Finset.disjoint_union_right.mpr ⟨hT0_disj u1 hru1,
      Finset.disjoint_union_right.mpr ⟨hT0_disj u2 hru2, hT0_disj u3 hru3⟩⟩
  have hAll_eq : T0 ∪ W = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hd1_23 : Disjoint S1 (S2 ∪ S3) := Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩
    have hc : (T0 ∪ W).card = 10 := by
      rw [Finset.card_union_of_disjoint hdTW, Finset.card_union_of_disjoint hd1_23,
        Finset.card_union_of_disjoint hd23, hT0_card, hS1_c, hS2_c, hS3_c]
    have hle : (T0 ∪ W).card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  obtain ⟨y, hy1⟩ := Finset.card_pos.mp (by omega : 0 < S1.card)
  have hyW : y ∈ W := Finset.mem_union_left _ hy1
  have hu1y : G.Adj u1 y := by simpa [SimpleGraph.mem_neighborFinset] using Finset.mem_of_mem_erase hy1
  have hyr : y ≠ r := Finset.ne_of_mem_erase hy1
  let Ny : Finset V := (G.neighborFinset y).erase u1
  have hNy_card : Ny.card = 2 := by
    have hmem : u1 ∈ G.neighborFinset y := by simpa [SimpleGraph.mem_neighborFinset] using hu1y.symm
    rw [Finset.card_erase_of_mem hmem, SimpleGraph.card_neighborFinset_eq_degree, hdeg y]
  obtain ⟨x, z, hxz, hNy_eq⟩ := Finset.card_eq_two.mp hNy_card
  have hxNy : x ∈ Ny := by rw [hNy_eq]; simp
  have hzNy : z ∈ Ny := by rw [hNy_eq]; simp
  have hNy_sub_W : ∀ v ∈ Ny, v ∈ W := by
    intro v hv
    have hvu1 : v ≠ u1 := Finset.ne_of_mem_erase hv
    have hyv : G.Adj y v := by simpa [SimpleGraph.mem_neighborFinset] using Finset.mem_of_mem_erase hv
    have hvU : v ∈ T0 ∪ W := by rw [hAll_eq]; exact Finset.mem_univ v
    rcases Finset.mem_union.mp hvU with hvT | hvW
    · exfalso
      simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hvT
      rcases hvT with hvr | hv1 | hv2 | hv3
      · rw [hvr] at hyv; exact hno3 u1 y hru1 hyv.symm hu1y
      · exact hvu1 hv1
      · rw [hv2] at hyv
        exact hno2 u1 u2 hu12 r y hyr.symm hru1.symm hru2.symm hu1y hyv.symm
      · rw [hv3] at hyv
        exact hno2 u1 u3 hu13 r y hyr.symm hru1.symm hru3.symm hu1y hyv.symm
    · exact hvW
  have hyx : G.Adj y x := by simpa [SimpleGraph.mem_neighborFinset] using Finset.mem_of_mem_erase hxNy
  have hyz : G.Adj y z := by simpa [SimpleGraph.mem_neighborFinset] using Finset.mem_of_mem_erase hzNy
  have hxW_mem : x ∈ W := hNy_sub_W x hxNy
  have hzW_mem : z ∈ W := hNy_sub_W z hzNy
  have hT_W : ∀ t ∈ T0, ∀ w ∈ W, t ≠ w := fun t ht w hw heq =>
    Finset.disjoint_left.mp hdTW ht (heq ▸ hw)
  have hrT : r ∈ T0 := by simp [T0]
  have hu1T : u1 ∈ T0 := by simp [T0]
  have hu2T : u2 ∈ T0 := by simp [T0]
  have hu3T : u3 ∈ T0 := by simp [T0]
  have hC6 : ∀ (ui uj : V) (hi : G.Adj r ui) (hj : G.Adj r uj) (hij : ui ≠ uj)
      (huiT : ui ∈ T0) (hujT : uj ∈ T0)
      (a b : V) (haW : a ∈ W) (hbW : b ∈ W),
      a ∈ (G.neighborFinset ui).erase r → b ∈ (G.neighborFinset uj).erase r →
      G.Adj y a → G.Adj y b → False := by
    intro ui uj hi hj hij huiT hujT a b haW hbW ha hb hya hyb
    have haui : G.Adj ui a := by simpa [SimpleGraph.mem_neighborFinset] using Finset.mem_of_mem_erase ha
    have hbuj : G.Adj uj b := by simpa [SimpleGraph.mem_neighborFinset] using Finset.mem_of_mem_erase hb
    have hab : a ≠ b := fun heq =>
      Finset.disjoint_left.mp (hS_disj ui uj hij hi hj) ha (heq ▸ hb)
    have hnd : ([r, ui, a, y, b, uj] : List V).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true]
      refine ⟨⟨G.ne_of_adj hi, hT_W r hrT a haW, hT_W r hrT y hyW, hT_W r hrT b hbW, G.ne_of_adj hj⟩,
        ⟨hT_W ui huiT a haW, hT_W ui huiT y hyW, hT_W ui huiT b hbW, hij⟩,
        ⟨(G.ne_of_adj hya).symm, hab, (hT_W uj hujT a haW).symm⟩,
        ⟨G.ne_of_adj hyb, (hT_W uj hujT y hyW).symm⟩,
        ⟨(hT_W uj hujT b hbW).symm, not_false⟩⟩
    let c := OMA.Erdos64Cubic10.cyclicCopy (G := G) (n := 4)
      ([r,ui,a,y,b,uj] : List V).get (List.nodup_iff_injective_get.mp hnd) (by
        intro i
        fin_cases i
        · exact hi
        · exact haui
        · exact hya.symm
        · exact hyb
        · exact hbuj.symm
        · exact hj.symm)
    exact hno36 6 (Or.inr rfl) c ⟨0, rfl⟩
  have hxW : x ∈ S1 ∨ x ∈ S2 ∨ x ∈ S3 := by simpa [W, Finset.mem_union] using hxW_mem
  have hzW : z ∈ S1 ∨ z ∈ S2 ∨ z ∈ S3 := by simpa [W, Finset.mem_union] using hzW_mem
  rcases hxW with hx1 | hx2 | hx3 <;> rcases hzW with hz1 | hz2 | hz3
  · have hsub3 : ({y, x, z} : Finset V) ⊆ S1 := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    have hc3 : ({y, x, z} : Finset V).card = 3 := by
      simp [G.ne_of_adj hyx, G.ne_of_adj hyz, hxz]
    have hle := Finset.card_le_card hsub3
    omega
  · exact hC6 u1 u2 hru1 hru2 hu12 hu1T hu2T x z hxW_mem hzW_mem hx1 hz2 hyx hyz
  · exact hC6 u1 u3 hru1 hru3 hu13 hu1T hu3T x z hxW_mem hzW_mem hx1 hz3 hyx hyz
  · exact hC6 u2 u1 hru2 hru1 hu12.symm hu2T hu1T x z hxW_mem hzW_mem hx2 hz1 hyx hyz
  · have hyu2 : y ≠ u2 := (hT_W u2 hu2T y hyW).symm
    have hu2x : G.Adj u2 x := by simpa [SimpleGraph.mem_neighborFinset] using Finset.mem_of_mem_erase hx2
    have hu2z : G.Adj u2 z := by simpa [SimpleGraph.mem_neighborFinset] using Finset.mem_of_mem_erase hz2
    exact hno2 y u2 hyu2 x z hxz hyx hu2x hyz hu2z
  · exact hC6 u2 u3 hru2 hru3 hu23 hu2T hu3T x z hxW_mem hzW_mem hx2 hz3 hyx hyz
  · exact hC6 u3 u1 hru3 hru1 hu13.symm hu3T hu1T x z hxW_mem hzW_mem hx3 hz1 hyx hyz
  · exact hC6 u3 u2 hru3 hru2 hu23.symm hu3T hu2T x z hxW_mem hzW_mem hx3 hz2 hyx hyz
  · have hyu3 : y ≠ u3 := (hT_W u3 hu3T y hyW).symm
    have hu3x : G.Adj u3 x := by simpa [SimpleGraph.mem_neighborFinset] using Finset.mem_of_mem_erase hx3
    have hu3z : G.Adj u3 z := by simpa [SimpleGraph.mem_neighborFinset] using Finset.mem_of_mem_erase hz3
    exact hno2 y u3 hyu3 x z hxz hyx hu3x hyz hu3z
