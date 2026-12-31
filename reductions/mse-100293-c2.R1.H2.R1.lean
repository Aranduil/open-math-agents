import OMAReductions.R_mse_100293_c2_R1

-- Reduction mse-100293-c2.R1.H2.R1
-- Credit: @Dirac-sea1
-- Source: https://math.stackexchange.com/questions/100293/tiling-with-polyominos
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6033ae6a187ed782217bde2043619c60083a1b9b/reductions/mse-100293-c2.R1.lean
-- Original formalization by @Genbox, R1 and its window lemmas by @minimumnz.
-- Apache-2.0. Inspired by the scalar theory of Greenfeld and Tao,
-- https://arxiv.org/abs/2505.06757 . The issue in H1 is preserving an
-- exact cover across different orientations, with possibly different
-- affine relations. H2 has a local full-rank test for each domain size.
-- The same finite window must work for every possible local marking.

open OMA.S_mse_100293_c2 Finset Function

namespace OMA.R_mse_100293_c2_R1_H2_R1

/-- Periodic replacement under affine relations. Each of three chosen
orientations has a nontrivial integer affine equation on some finite
domain, valid at every translate. Unused orientations are allowed. -/
def H1 : Prop :=
  ∀ P : Finset (ℤ × ℤ), IsPolyomino P →
    (∃ a : Fin 4 → (ℤ × ℤ) → Bool,
      (∀ x, ∃! z : Fin 4 × ↥P, a z.1 (x-rot90^[z.1.val] z.2.val) = true) ∧
      ∃ e : Fin 4, ∀ i, i ≠ e → ∃ (D : Finset (ℤ × ℤ)) (c : (ℤ × ℤ) → ℤ),
        (∃ d ∈ D, c d ≠ 0) ∧ ∀ x y : ℤ × ℤ,
          (∑ d ∈ D, if a i (x-d) then c d else 0) =
          ∑ d ∈ D, if a i (y-d) then c d else 0) →
    ∃ (T : Set (Finset (ℤ × ℤ))) (v : ℤ × ℤ), v ≠ 0 ∧
      (∀ A ∈ T, IsCopy P A) ∧ (∀ x, ∃! A, A ∈ T ∧ x ∈ A) ∧
      ∀ A ∈ T, A.image (· + v) ∈ T

/-- High local complexity. On each finite domain D some finite test W
forces two different orientation columns to have full affine span on D.
All translates based in W count. The two columns may depend on the
local placement array, which is only tested for coverage on W. -/
def H2 : Prop :=
  ∀ P : Finset (ℤ × ℤ), IsPolyomino P →
    (∀ W : Finset (ℤ × ℤ), ∃ a : Fin 4 → (ℤ × ℤ) → Bool,
      ∀ x ∈ W, ∃! z : Fin 4 × ↥P, a z.1 (x-rot90^[z.1.val] z.2.val) = true) →
    (∀ D : Finset (ℤ × ℤ), ∃ W : Finset (ℤ × ℤ), ∀ a : Fin 4 → (ℤ × ℤ) → Bool,
      (∀ x ∈ W, ∃! z : Fin 4 × ↥P, a z.1 (x-rot90^[z.1.val] z.2.val) = true) →
      ∃ i j : Fin 4, i ≠ j ∧ ∀ k, k = i ∨ k = j → ∀ c : (ℤ × ℤ) → ℤ,
        (∃ d ∈ D, c d ≠ 0) → ∃ x ∈ W, ∃ y ∈ W,
          (∑ d ∈ D, if a k (x-d) then c d else 0) ≠
          ∑ d ∈ D, if a k (y-d) then c d else 0) →
    ∃ Q : Finset (ℤ × ℤ), IsPolyomino Q ∧ P.card < Q.card ∧ TilesBy P ↑Q ∧
      TilesBy Q Set.univ

lemma turn_inj (k : ℕ) : Injective (rot90^[k]) := by
  apply Injective.iterate
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simpa [rot90, and_comm] using h

lemma turn_mod (k : ℕ) (x : ℤ × ℤ) : rot90^[k % 4] x = rot90^[k] x := by
  have four : rot90^[4] = id := by
    funext z
    simp [iterate_succ_apply', rot90]
  calc
    _ = rot90^[k % 4 + 4 * (k / 4)] x := by
      rw [iterate_add_apply, iterate_mul, four, iterate_id, id_eq]
    _ = _ := by rw [Nat.mod_add_div]


lemma to_positions {P : Finset (ℤ × ℤ)}
    {T : Finset (Finset (ℤ × ℤ))} (cp : ∀ A ∈ T, IsCopy P A) :
    ∃ a : Fin 4 → (ℤ × ℤ) → Bool, ∀ x,
      (∃! A, A ∈ T ∧ x ∈ A) →
      ∃! z : Fin 4 × ↥P, a z.1 (x-rot90^[z.1.val] z.2.val) = true := by
  classical
  have pose (A : ↥T) : ∃ (k : Fin 4) (v : ℤ × ℤ),
      A.val = P.image fun p => rot90^[k.val] p + v := by
    obtain ⟨k,v,e⟩ := cp _ A.property
    exact ⟨⟨k%4,Nat.mod_lt k (by decide : 0 < 4)⟩,v,by simpa only [turn_mod] using e⟩
  choose k v eq using pose
  let a := fun (i : Fin 4) (z : ℤ × ℤ) => decide (∃ A : ↥T, k A = i ∧ v A = z)
  refine ⟨a,fun x hx => ?_⟩
  obtain ⟨A,⟨hA,xa⟩,unique⟩ := hx
  let B : ↥T := ⟨A,hA⟩
  obtain ⟨p,hp,pe⟩ := mem_image.mp (show x ∈ P.image (fun y => rot90^[(k B).val] y + v B)
    from (eq B) ▸ (show x ∈ B.val from xa))
  refine ⟨(k B,⟨p,hp⟩),decide_eq_true ⟨B,rfl,by simp only [← pe,add_sub_cancel_left]⟩,?_⟩
  rintro ⟨i,⟨z,hz⟩⟩ h
  obtain ⟨C,ki,ve⟩ := of_decide_eq_true h
  change k C = i at ki
  change v C = x-rot90^[i.val] z at ve
  subst i
  have xc : x ∈ C.val := by
    rw [eq C]
    exact mem_image.mpr ⟨z,hz,by rw [ve,add_sub_cancel]⟩
  have cb : C = B := Subtype.ext (unique _ ⟨C.property,xc⟩)
  subst C
  have zp : z = p := turn_inj _ (add_right_cancel
    ((show rot90^[(k B).val] z + v B = x by rw [ve,add_sub_cancel]).trans pe.symm))
  subst z
  rfl

/-- A finite list of sites witnesses all the D-patterns of a given array. -/
lemma witnesses (D : Finset (ℤ × ℤ)) (a : Fin 4 → (ℤ × ℤ) → Bool) :
    ∃ X : Finset (ℤ × ℤ), ∀ x, ∃ y ∈ X, ∀ i, ∀ d ∈ D, a i (x-d) = a i (y-d) := by
  classical
  let pat := fun (x : ℤ × ℤ) (i : Fin 4) (d : ↥D) => a i (x-d.val)
  let X := univ.image (Function.invFun pat)
  refine ⟨X,fun x => ⟨_,mem_image_of_mem _ (mem_univ (pat x)),?_⟩⟩
  intro i d hd
  exact congrFun (congrFun (Function.invFun_eq (show pat x ∈ Set.range pat from Set.mem_range_self x)).symm i) ⟨d,hd⟩

lemma at_most_one (p : Fin 4 → Prop)
    (h : ¬∃ i j, i ≠ j ∧ ∀ k, k = i ∨ k = j → p k) :
    ∃ e, ∀ i, i ≠ e → ¬p i := by
  by_cases ex : ∃ i, p i
  · obtain ⟨e,he⟩ := ex
    refine ⟨e,fun i ne hi => h ⟨i,e,ne,fun k hk => ?_⟩⟩
    rcases hk with rfl|rfl <;> assumption
  · exact ⟨0,fun _ _ hp => ex ⟨_,hp⟩⟩

/-- Unbounded coefficients need not converge. After the marking limit is
fixed, a single approximating window realizes every one of its patterns. -/
lemma local_rank {P : Finset (ℤ × ℤ)} (D : Finset (ℤ × ℤ))
    (low : ∀ W : Finset (ℤ × ℤ), ∃ a : Fin 4 → (ℤ × ℤ) → Bool,
      (∀ x ∈ W, ∃! z : Fin 4 × ↥P, a z.1 (x-rot90^[z.1.val] z.2.val) = true) ∧
      ∃ e : Fin 4, ∀ i, i ≠ e → ∃ c : (ℤ × ℤ) → ℤ,
        (∃ d ∈ D, c d ≠ 0) ∧ ∀ x ∈ W, ∀ y ∈ W,
          (∑ d ∈ D, if a i (x-d) then c d else 0) =
          ∑ d ∈ D, if a i (y-d) then c d else 0) :
    ∃ a : Fin 4 → (ℤ × ℤ) → Bool,
      (∀ x, ∃! z : Fin 4 × ↥P, a z.1 (x-rot90^[z.1.val] z.2.val) = true) ∧
      ∃ e : Fin 4, ∀ i, i ≠ e → ∃ (S : Finset (ℤ × ℤ)) (c : (ℤ × ℤ) → ℤ),
        (∃ d ∈ S, c d ≠ 0) ∧ ∀ x y : ℤ × ℤ,
          (∑ d ∈ S, if a i (x-d) then c d else 0) =
          ∑ d ∈ S, if a i (y-d) then c d else 0 := by
  classical
  choose b cover e r using low
  let g := fun (W : Finset (ℤ × ℤ)) (x : ℤ × ℤ) (i : Fin 4) => b W i x
  obtain ⟨u,h⟩ := rado_selection (β:=fun _ : ℤ × ℤ => Fin 4 → Bool) g
  let a := fun i x => u x i
  refine ⟨a,?_,?_⟩
  · intro x
    let pose := fun z : Fin 4 × ↥P => x-rot90^[z.1.val] z.2.val
    obtain ⟨W,hw,eq⟩ := h (insert x (univ.image pose))
    have same (z : Fin 4 × ↥P) : a z.1 (pose z) = b W z.1 (pose z) :=
      congrFun (eq _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ z)))) _
    change ∃! z : Fin 4 × ↥P, a z.1 (pose z) = true
    simp only [same]
    exact cover W x (hw (mem_insert_self _ _))
  · obtain ⟨X,rep⟩ := witnesses D a
    let Y := (X ×ˢ D).image (fun p => p.1-p.2)
    obtain ⟨W,hw,eq⟩ := h (X ∪ Y)
    refine ⟨e W,fun i hi => ?_⟩
    obtain ⟨c,nz,t⟩ := r W i hi
    have site (x) : ∃ y ∈ W, (∑ d ∈ D, if a i (x-d) then c d else 0) =
        ∑ d ∈ D, if b W i (y-d) then c d else 0 := by
      obtain ⟨y,hy,ey⟩ := rep x
      refine ⟨y,hw (mem_union_left _ hy),sum_congr rfl fun d hd => ?_⟩
      have mem : y-d ∈ Y := mem_image.mpr ⟨(y,d),mem_product.mpr ⟨hy,hd⟩,rfl⟩
      have eb : a i (y-d) = b W i (y-d) := congrFun (eq _ (mem_union_right _ mem)) i
      rw [ey i d hd,eb]
    refine ⟨D,c,nz,fun x y => ?_⟩
    obtain ⟨l,hl,el⟩ := site x
    obtain ⟨j,hj,ej⟩ := site y
    exact el.trans ((t _ hl _ hj).trans ej.symm)

theorem main : H1 → H2 → OMA.R_mse_100293_c2_R1.H2 := by
  intro affine hard P poly loc _ no
  classical
  suffices step : ∃ Q : Finset (ℤ × ℤ), IsPolyomino Q ∧ P.card < Q.card ∧
      TilesBy P ↑Q ∧ TilesBy Q Set.univ by
    obtain ⟨Q,q,b,t,u⟩ := step
    exact ⟨{Q},fun W => ⟨Q,mem_singleton_self _,⟨q,b,t⟩,
      OMA.R_mse_100293_c2_R1.PolyPatch.to_windows u W⟩⟩
  apply hard P poly
  · intro W
    obtain ⟨T,cp,ex⟩ := loc W
    obtain ⟨a,ha⟩ := to_positions cp
    exact ⟨a,fun x hx => ha _ (ex _ hx)⟩
  intro D
  by_contra h
  have bad := not_exists.mp h
  have failing (W : Finset (ℤ × ℤ)) :
      ∃ a : Fin 4 → (ℤ × ℤ) → Bool,
      (∀ x ∈ W, ∃! z : Fin 4 × ↥P, a z.1 (x-rot90^[z.1.val] z.2.val) = true) ∧
      ∃ e : Fin 4, ∀ i, i ≠ e → ∃ c : (ℤ × ℤ) → ℤ,
        (∃ d ∈ D, c d ≠ 0) ∧ ∀ x ∈ W, ∀ y ∈ W,
          (∑ d ∈ D, if a i (x-d) then c d else 0) =
          ∑ d ∈ D, if a i (y-d) then c d else 0 := by
    obtain ⟨a,b⟩ := not_forall.mp (bad W)
    obtain ⟨r,n⟩ := Classical.not_imp.mp b
    obtain ⟨e,q⟩ := at_most_one _ n
    refine ⟨a,r,e,fun i hi => ?_⟩
    obtain ⟨c,t⟩ := not_forall.mp (q i hi)
    obtain ⟨nz,notpair⟩ := Classical.not_imp.mp t
    exact ⟨c,nz,fun x hx y hy => Classical.byContradiction
      (fun neq => notpair ⟨x,hx,y,hy,neq⟩)⟩
  obtain ⟨T,v,nz,cp,uniq,p⟩ := affine P poly (local_rank D failing)
  obtain ⟨W,block⟩ := no v nz
  choose A hA using fun x => (uniq x).exists
  apply block
  refine ⟨W.image A,?_,?_,?_⟩
  · intro B hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp hb
    exact cp _ (hA x).1
  · intro x hx
    refine ⟨A x,⟨mem_image_of_mem _ hx,(hA x).2⟩,?_⟩
    rintro B ⟨hb,xb⟩
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb
    exact (uniq x).unique ⟨(hA y).1,xb⟩ (hA x)
  · intro x _ xv B hb xb
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨x+v,xv,(uniq (x+v)).unique (hA _) ⟨p _ (hA y).1,mem_image_of_mem _ xb⟩⟩

end OMA.R_mse_100293_c2_R1_H2_R1
