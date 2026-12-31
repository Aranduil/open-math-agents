import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R1

/-!
For an independent set that meets every independent seven-set, every vertex
whose neighborhood contains a seven-set is forbidden. We can then exclude
further vertices using the already forbidden vertices together with their
neighborhoods. Once the excluded set contains an independent seven-set, no
such transversal exists.

On the published Brinkmann--Goedgebeur graph6 catalogue, one round suffices
for 444100 graphs, two for another 33035, and three for the remaining seven.
The seven representatives below are at one-based indices 28837, 28845,
66342, 80591, 113083, 123464 and 124090. H1 is the open classification
obligation. H2 asks for directly checkable witnesses on just those seven.
The bit for the pair i < j is numbered j*(j-1)/2+i, starting at zero.
Source: https://users.cecs.anu.edu.au/~bdm/data/ramsey.html
-/
-- Credit: @ipt01titus
namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R3
open SimpleGraph Finset

def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 27), G.CliqueFree 3 → Gᶜ.CliqueFree 8 →
    (∃ d : Fin 27 → ℕ,
      (∀ v, d v < 2 → ∃ S : Finset (Fin 27), Gᶜ.IsNClique 7 S ∧
        ∀ x ∈ S, d x < d v ∨ G.Adj v x) ∧
      ∃ S : Finset (Fin 27), Gᶜ.IsNClique 7 S ∧ ∀ x ∈ S, d x < 2) ∨
    ∃ (k : Fin 7) (e : Equiv.Perm (Fin 27)), ∀ x y : Fin 27,
      let a := max x.val y.val
      G.Adj (e x) (e y) ↔ x ≠ y ∧
        (#[0x3460401c408010080582002454281250a00a2091202c06001010948807e0401e0105442ed04841814070e0a0, 0x3460401c408010080582002454281250a00a2091202c06001010948807e0001e0105442ed04841814070e0a0, 0x40f0003a0100249001909530113402600281188274800000a803086680804c828408a013082944415170e0a0, 0x39220018408a01001484180a020105880233080404310622004822a290001f984101631308a944415070e080, 0x48940904a420e0018029040c1891042002819482342460000841581c09000848001c42ed04841914132c0a0, 0x40d0301a0242015010295100202074012162a8080284a074810418c0840405280001c0aed04841915022c0a0, 0x624003004b480c542004040c59021222440202302830041240300320d4808b80504029000a89725d016060a4] : Array ℕ)[k.val]!.testBit (a * (a-1) / 2 + min x.val y.val) = true

def H2 : Prop :=
  ∀ k : Fin 7,
    let g := (#[0x3460401c408010080582002454281250a00a2091202c06001010948807e0401e0105442ed04841814070e0a0, 0x3460401c408010080582002454281250a00a2091202c06001010948807e0001e0105442ed04841814070e0a0, 0x40f0003a0100249001909530113402600281188274800000a803086680804c828408a013082944415170e0a0, 0x39220018408a01001484180a020105880233080404310622004822a290001f984101631308a944415070e080, 0x48940904a420e0018029040c1891042002819482342460000841581c09000848001c42ed04841914132c0a0, 0x40d0301a0242015010295100202074012162a8080284a074810418c0840405280001c0aed04841915022c0a0, 0x624003004b480c542004040c59021222440202302830041240300320d4808b80504029000a89725d016060a4] : Array ℕ)[k.val]!
    let edge (x y : Fin 27) := g.testBit
      (max x.val y.val * (max x.val y.val - 1) / 2 + min x.val y.val)
    let good (S : Finset (Fin 27)) := S.card = 7 ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → edge x y = false
    ∃ (d : Fin 27 → ℕ) (W : Fin 28 → Finset (Fin 27)),
      (∀ i, good (W i)) ∧
      (∀ v, d v < 3 → ∀ x ∈ W v.castSucc, d x < d v ∨ (v ≠ x ∧ edge v x = true)) ∧
      ∀ x ∈ W (Fin.last 27), d x < 3

lemma ranked_exclusion {V : Type} (G : SimpleGraph V) (d : V → ℕ) (rounds : ℕ)
    (step : ∀ v, d v < rounds → ∃ S : Finset V, Gᶜ.IsNClique 7 S ∧
      ∀ x ∈ S, d x < d v ∨ G.Adj v x)
    (last : ∃ S : Finset V, Gᶜ.IsNClique 7 S ∧ ∀ x ∈ S, d x < rounds)
    (T : Finset V) (ind : Gᶜ.IsClique T) :
    ∃ S : Finset V, Gᶜ.IsNClique 7 S ∧ Disjoint S T := by
  classical
  by_contra! hits
  have excluded (j : ℕ) : ∀ v, d v = j → j < rounds → v ∉ T := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro v hv hj hvT
      obtain ⟨S, hs, cover⟩ := step v (by omega)
      apply hits S hs
      apply Finset.disjoint_left.mpr
      intro x hx hxT
      rcases cover x hx with lt | adj
      · exact ih (d x) (by omega) x rfl (by omega) hxT
      · exact ((compl_adj _ _ _).mp (ind hvT hxT adj.ne)).2 adj
  obtain ⟨S,hs,hr⟩ := last
  exact hits S hs (Finset.disjoint_left.mpr fun x hx => excluded (d x) x rfl (hr x hx))

theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R1.H2 := by
  intro classify cert G tri free T ind _ _
  rcases classify G tri free with ⟨d,steps,last⟩ | ⟨k,e,adj⟩
  · exact ranked_exclusion G d 2 steps last T ind
  obtain ⟨d,W,good,steps,last⟩ := cert k
  have mapped (i : Fin 28) : Gᶜ.IsNClique 7 ((W i).map e.toEmbedding) := by
    refine ⟨?_,(card_map _).trans (good i).1⟩
    intro x hx y hy ne
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    refine (compl_adj _ _ _).mpr ⟨ne,fun h => ?_⟩
    have hfalse := (good i).2 a ha b hb (fun he => ne (congrArg e he))
    exact Bool.noConfusion (hfalse.symm.trans ((adj a b).mp h).2)
  apply ranked_exclusion G (fun v => d (e.symm v)) 3 ?_ ?_ T ind
  · intro v hv
    let i := e.symm v
    refine ⟨(W i.castSucc).map e.toEmbedding,mapped _,?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    rcases steps i hv x hx with lt | edge
    · exact Or.inl (by simpa [i] using lt)
    · exact Or.inr (by simpa [i] using (adj i x).mpr edge)
  · refine ⟨(W (Fin.last 27)).map e.toEmbedding,mapped _,?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    simpa using last x hx
end OMA.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R3
