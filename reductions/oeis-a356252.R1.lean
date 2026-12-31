import OMAStatements.S_oeis_a356252

-- Credit: @soyo-seoul
-- The geometric bridge inequality is suggested by @huynd2210's LTS note
-- of 2026-12-29. The wiki records a nine-line three-star example where
-- every bipartition shares four supports, so sparse cuts alone do not suffice.
namespace OMA.R_oeis_a356252_R1
open OMA.S_oeis_a356252 Finset

/-- Restrict and renumber both the stars and the actual union of their supports. -/
private lemma restrictDrawing {n k : ℕ} (lines : Fin k → AffineSubspace ℝ Plane)
    (tips crossings : Fin n → Fin 5 → Plane) (A : Fin n → Finset (Fin k))
    (hl : ∀ l, Module.finrank ℝ (lines l).direction = 1)
    (ht : ∀ s, InConvexOrder (tips s))
    (hx : ∀ s i, crossings s i ∈ diagonal (tips s) i ∩ diagonal (tips s) (i+1))
    (ha : ∀ s i, ∃ l ∈ A s, diagonal (tips s) i ⊆ (lines l : Set Plane))
    (hp : Pairwise (fun s t => Disjoint (interior (filledStar (tips s) (crossings s)))
      (interior (filledStar (tips t) (crossings t)))))
    (S : Finset (Fin n)) : CanDraw S.card (S.biUnion A).card := by
  let f : Fin S.card → Fin n := fun i => (S.equivFin.symm i).val
  have hf : Function.Injective f := fun _ _ h =>
    S.equivFin.symm.injective (Subtype.ext h)
  let U := S.biUnion A
  refine ⟨fun j => lines (U.equivFin.symm j).val, tips ∘ f, crossings ∘ f,
    fun j => hl _, fun i => ht _, fun i => hx _, ?_, fun _ _ h => hp (hf.ne h)⟩
  intro s i
  obtain ⟨l,hlA,hsub⟩ := ha (f s) i
  have hlu : l ∈ U := mem_biUnion.mpr ⟨f s,(S.equivFin.symm s).property,hlA⟩
  refine ⟨U.equivFin ⟨l,hlu⟩, ?_⟩
  simpa only [Equiv.symm_apply_apply,Function.comp_apply] using hsub

private lemma countIncidences {n k : ℕ} (A : Fin n → Finset (Fin k)) :
    (∑ s, (A s).card) = ∑ l, (univ.filter fun s => l ∈ A s).card := by
  simp only [card_filter]
  rw [sum_comm]
  simp

/-- Each cut around a single star charges at least four incidences to
    multiply used lines. Count one unit twice for a used line, and one
    additional unit per incident star if the line is shared. This costs
    at most twice its incidence count, even for lines of high multiplicity. -/
private lemma denseBound {n k : ℕ} (hn : 1 < n)
    (A : Fin n → Finset (Fin k)) (hA : ∀ s, (A s).card ≤ 5)
    (hc : ∀ S : Finset (Fin n), S.Nonempty → Sᶜ.Nonempty →
      4 ≤ (S.biUnion A ∩ Sᶜ.biUnion A).card) :
    ((univ : Finset (Fin n)).biUnion A).card ≤ 3*n := by
  let B : Fin n → Finset (Fin k) := fun s => A s ∩ ({s}ᶜ : Finset (Fin n)).biUnion A
  let U := (univ : Finset (Fin n)).biUnion A
  have hB (s : Fin n) : 4 ≤ (B s).card := by
    have h := card_compl_add_card ({s} : Finset (Fin n))
    rw [card_singleton,Fintype.card_fin] at h
    simpa only [B,singleton_biUnion] using
      hc {s} (singleton_nonempty s) (card_pos.mp (by omega))
  have hsumA : (∑ s, (A s).card) ≤ n*5 := by
    simpa using (sum_le_sum (s := univ) (fun s _ => hA s))
  have hsumB : n*4 ≤ ∑ s, (B s).card := by
    simpa using (sum_le_sum (s := univ) (fun s _ => hB s))
  have costs (l : Fin k) :
      2 * (if l ∈ U then 1 else 0) + (univ.filter fun s => l ∈ B s).card ≤
      2 * (univ.filter fun s => l ∈ A s).card := by
    have hle := card_le_card (show (univ.filter fun s => l ∈ B s) ⊆
        (univ.filter fun s => l ∈ A s) from fun s hs =>
      mem_filter.mpr ⟨mem_univ _,(mem_inter.mp (mem_filter.mp hs).2).1⟩)
    by_cases h : l ∈ U
    · rw [if_pos h]
      by_cases he : (univ.filter fun s => l ∈ B s).Nonempty
      · obtain ⟨s,hs⟩ := he
        obtain ⟨ha,hu⟩ := mem_inter.mp (mem_filter.mp hs).2
        obtain ⟨t,ht,hat⟩ := mem_biUnion.mp hu
        have hts : t ≠ s := by simpa using ht
        have htwo : 1 < (univ.filter fun s => l ∈ A s).card :=
          one_lt_card.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,hat⟩,s,
            mem_filter.mpr ⟨mem_univ _,ha⟩,hts⟩
        omega
      · obtain ⟨s,_,hs⟩ := mem_biUnion.mp h
        have hpos : 0 < (univ.filter fun s => l ∈ A s).card :=
          card_pos.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
        rw [← card_pos] at he
        omega
    · rw [if_neg h]
      omega
  have total := sum_le_sum (s := univ) (fun l _ => costs l)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← countIncidences,← countIncidences] at total
  have hu : (∑ l : Fin k, if l ∈ U then 1 else 0) = U.card := by simp
  rw [hu] at total
  change U.card ≤ 3*n
  omega

/-- Bridge two nonempty drawings, allowing them both to be repositioned.
    One additional star is to be drawn while saving one line in total. -/
def H1 : Prop :=
  ∀ r s u v : ℕ, 0 < r → 0 < s → CanDraw r u → CanDraw s v →
    ∃ w : ℕ, w + 1 ≤ u + v ∧ CanDraw (r+s+1) w

/-- The irreducible case. Only drawings with at most three lines per star
    on average are needed. Every partition of the stars must have at least
    four lines used on both sides. The conclusion allows a complete redraw. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 < n → k ≤ 3*n →
    ∀ (lines : Fin k → AffineSubspace ℝ Plane)
      (tips crossings : Fin n → Fin 5 → Plane) (A : Fin n → Finset (Fin k)),
      (∀ l, Module.finrank ℝ (lines l).direction = 1) →
      (∀ s, InConvexOrder (tips s)) →
      (∀ s i, crossings s i ∈ diagonal (tips s) i ∩ diagonal (tips s) (i+1)) →
      (∀ s, (A s).card ≤ 5) →
      (∀ s i, ∃ l ∈ A s, diagonal (tips s) i ⊆ (lines l : Set Plane)) →
      Pairwise (fun s t => Disjoint (interior (filledStar (tips s) (crossings s)))
        (interior (filledStar (tips t) (crossings t)))) →
      (∀ S : Finset (Fin n), S.Nonempty → Sᶜ.Nonempty →
        4 ≤ (S.biUnion A ∩ Sᶜ.biUnion A).card) →
      ∃ w : ℕ, w ≤ k+2 ∧ CanDraw (n+1) w

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a356252.main := by
  intro bridge dense n hn
  by_contra! hbad
  have hmore : {k | CanDraw (n+1) k}.Nonempty := by
    by_contra h
    have hzero : minLines (n+1) = 0 := by
      unfold minLines
      rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty]
    omega
  obtain ⟨m,lines',tips',crossings',hl',ht',hx',ha',hp'⟩ := hmore
  have someDrawing : CanDraw n m :=
    ⟨lines',fun s => tips' s.castSucc,fun s => crossings' s.castSucc,hl',
      fun s => ht' _,fun s => hx' _,fun s => ha' _,
      fun _ _ h => hp' (Fin.castSucc_injective _ |>.ne h)⟩
  let k := minLines n
  have best : CanDraw n k :=
    Nat.sInf_mem (s := {b | CanDraw n b}) ⟨m,someDrawing⟩
  obtain ⟨lines,tips,crossings,hl,ht,hx,ha,hp⟩ := best
  choose f hf using ha
  let A : Fin n → Finset (Fin k) := fun s => univ.image (f s)
  have hA (s : Fin n) : (A s).card ≤ 5 :=
    card_image_le.trans (by simp)
  have cover (s i) : ∃ l ∈ A s, diagonal (tips s) i ⊆ (lines l : Set Plane) :=
    ⟨f s i,mem_image_of_mem _ (mem_univ _),hf s i⟩
  have subdraw := restrictDrawing lines tips crossings A hl ht hx cover hp
  have hc (S : Finset (Fin n)) (hs : S.Nonempty) (htc : Sᶜ.Nonempty) :
      4 ≤ (S.biUnion A ∩ Sᶜ.biUnion A).card := by
    have size := card_compl_add_card S
    rw [Fintype.card_fin] at size
    obtain ⟨w,hw,hd⟩ := bridge _ _ _ _ (card_pos.mpr hs) (card_pos.mpr htc)
      (subdraw S) (subdraw Sᶜ)
    rw [show S.card + Sᶜ.card = n by omega] at hd
    have hw' : minLines (n+1) ≤ w := Nat.sInf_le (s := {b | CanDraw (n+1) b}) hd
    have hcount := card_inter_add_card_union (S.biUnion A) (Sᶜ.biUnion A)
    have hle := card_le_univ (S.biUnion A ∪ Sᶜ.biUnion A)
    rw [Fintype.card_fin] at hle
    change k + 2 < minLines (n+1) at hbad
    omega
  have hu := subdraw univ
  rw [card_univ,Fintype.card_fin] at hu
  have hku : k ≤ (univ.biUnion A).card := Nat.sInf_le (s := {b | CanDraw n b}) hu
  obtain ⟨w,hw,hd⟩ := dense n k hn (hku.trans (denseBound hn A hA hc))
    lines tips crossings A hl ht hx hA cover hp hc
  exact hbad.not_ge ((Nat.sInf_le (s := {b | CanDraw (n+1) b}) hd).trans hw)

end OMA.R_oeis_a356252_R1
