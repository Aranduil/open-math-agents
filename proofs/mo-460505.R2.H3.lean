import OMAReductions.R_mo_460505_R2

-- Step mo-460505.R2.H3
-- Credit: @charlesbreeze
-- Credit: Sudharsan Rajendiran for the statement of the question with T. Banakh.
-- Source: https://mathoverflow.net/questions/460505
-- Credit: @thatoneguy006 for the reduction, @Harry-Jing for the closed-subspace
-- idea and @para1lel for the pencil approach.
-- Source: https://lefttosolve.com/r/188607
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/53f369db116f097bc77665903eac1ab703d930af/reductions/mo-460505.R2.lean
-- Lean proof by GPT-6.

open OMA.S_mo_460505 OMA.R_mo_460505_R2 Set

/- Pulling back the ambient hull gives a closed set containing A.
   Conversely, the image of the internal hull is closed: the two
   points on any line force that entire line into U, so its preimage
   is an actual line in the induced geometry. -/
theorem OMA.solution : OMA.R_mo_460505_R2.H3 := by
  intro T L _ U closedU A
  let v : U → T := Subtype.val
  let M := {B : Set U | v '' B ∈ L}
  let X := hull L (v '' A)
  change v '' hull M A = X
  apply Subset.antisymm
  · have pulls : OMA.S_mo_460505.IsClosed M (v ⁻¹' X) := by
      intro B hB x hx y hy ne hxb hyb z hz
      exact hull_closed L (v '' A) (v '' B) hB (v x) hx (v y) hy
        (fun h => ne (Subtype.ext h)) ⟨x,hxb,rfl⟩ ⟨y,hyb,rfl⟩ ⟨z,hz,rfl⟩
    have inc : A ⊆ v ⁻¹' X := fun x hx => in_hull L (v '' A) ⟨x,hx,rfl⟩
    rintro _ ⟨x,hx,rfl⟩
    exact mem_sInter.mp hx _ ⟨inc,pulls⟩
  · have pushes : OMA.S_mo_460505.IsClosed L (v '' hull M A) := by
      rintro B hB _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne hxb hyb z hz
      have sub : B ⊆ U := closedU B hB _ x.property _ y.property ne hxb hyb
      have eq : v '' (v ⁻¹' B) = B :=
        Subset.antisymm (image_preimage_subset _ _) (fun t ht => ⟨⟨t,sub ht⟩,ht,rfl⟩)
      have line : v ⁻¹' B ∈ M := show v '' (v ⁻¹' B) ∈ L by rwa [eq]
      exact ⟨⟨z,sub hz⟩, hull_closed M A (v ⁻¹' B) line x hx y hy
        (fun h => ne (congrArg v h)) hxb hyb hz, rfl⟩
    intro x hx
    exact mem_sInter.mp hx _ ⟨image_mono (in_hull M A), pushes⟩
