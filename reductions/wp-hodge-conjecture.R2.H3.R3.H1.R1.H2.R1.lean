import OMAReductions.R_wp_hodge_conjecture_R2_H3_R3_H1_R1

-- Credit: @drdedge
/-!
# A geometric loop criterion on the two-chart intersection

This is a conditional step under #402689, built on @William7743's
Segre detector (#326797). Original statement by @Hennyrick.

H1 contains no top cochain or local primitives. The remaining geometric
task is to exhibit a chain on the intersection bounding in each chart.
Weight its projected front edges by evaluating the given functional on
the rear faces. This one-dimensional trace must fail to bound in the
base intersection. No winding number, orientation or multiplicity is fixed.

H2 detects any such trace by every jump of primitives of a nonzero
orientation class. H3 is a general chain calculation sending a supported
filling to a supported filling by taking the weighted front faces.
-/
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2_H3_R3
namespace OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k j: ℕ, k+1 ≤ j → j+1 ≤ d → j+1 ≤ 2*k →
  let r := 2*k
  let B := HSpace n
  let S := HSpace 1
  ∀ c: Chain r B, ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω, OffDiagonalTest X d k ω → period ω c = 0) →
  (∃ Y, Y ⊆ X ∧ SmallSupport n (j+1) Y ∧
    ∃ a: Chain r B, ChainIn Y a ∧ IsCycle a ∧
      ∃ b, ChainIn X b ∧ boundary r b = c-a) →
  ∀ L: Chain r B →ₗ[ℚ] ℚ, (∀ b, ChainIn X b → L (boundary r b) = 0) → L c ≠ 0 →
  let U := fun i: Fin 2 => {x: S | ∃ z: Fin 2 → ℂ, z ≠ 0 ∧ projPt z = x ∧ z i ≠ 0}
  ∃ (N: ℕ) (e: Fin (n+1) × Fin 2 ≃ Fin (N+1))
    (Y: Set (HSpace N)) (F: C(HSpace N,B)) (P: C(HSpace N,S)),
  let V := fun i => Y ∩ P ⁻¹' U i
  let a: C(BarySimplex 1,BarySimplex (r+1)) :=
    ⟨_root_.stdSimplex.map (fun i: Fin 2 => (⟨i.val,by omega⟩: Fin (r+2))),
      _root_.stdSimplex.continuous_map _⟩
  let b: C(BarySimplex r,BarySimplex (r+1)) :=
    ⟨_root_.stdSimplex.map (fun i: Fin (r+1) => (⟨1+i.val,by omega⟩: Fin (r+2))),
      _root_.stdSimplex.continuous_map _⟩
  SmallSupport N (j+1) Y ∧
  (∀ y ∈ Y, ∃ (z: Fin (n+1) → ℂ) (w: Fin 2 → ℂ), z ≠ 0 ∧ w ≠ 0 ∧
    projPt (fun h => z (e.symm h).1 * w (e.symm h).2) = y ∧
    projPt z ∈ X ∧ F y = projPt z ∧ P y = projPt w) ∧
  (∀ (z: Fin (n+1) → ℂ) (w: Fin 2 → ℂ), z ≠ 0 → w ≠ 0 →
    P (projPt (fun h => z (e.symm h).1 * w (e.symm h).2)) = projPt w) ∧
  ∃ w: Chain (r+1) (HSpace N), ChainIn (V 0 ∩ V 1) w ∧
    (∀ i, ∃ u, ChainIn (V i) u ∧ boundary (r+1) u = w) ∧
    ¬ ∃ v, ChainIn (U 0 ∩ U 1) v ∧ boundary 1 v =
      Finsupp.linearCombination ℚ (fun s: Simplex (r+1) (HSpace N) =>
        L (Finsupp.single (F.comp (s.comp b)) 1) • Finsupp.single (P.comp (s.comp a)) (1:ℚ)) w

def H2 : Prop :=
  let S := HSpace 1
  let D: Set S := {x | ∃ z: Fin 2 → ℂ, z ≠ 0 ∧ projPt z = x}
  let U := fun i: Fin 2 => {x: S | ∃ z: Fin 2 → ℂ, z ≠ 0 ∧ projPt z = x ∧ z i ≠ 0}
  ∀ α: Chain 2 S →ₗ[ℚ] ℚ, (∀ b, ChainIn D b → α (boundary 2 b) = 0) →
  (∃ z, ChainIn D z ∧ IsCycle z ∧ α z ≠ 0) →
  ∀ K: Fin 2 → Chain 1 S →ₗ[ℚ] ℚ,
  (∀ i, ∀ b, ChainIn (U i) b → K i (boundary 1 b) = α b) →
  ∀ t: Chain 1 S, (∀ i, ∃ u, ChainIn (U i) u ∧ boundary 1 u = t) →
    (¬ ∃ v, ChainIn (U 0 ∩ U 1) v ∧ boundary 1 v = t) → (K 0 - K 1) t ≠ 0

def H3 : Prop :=
  ∀ (N n r : ℕ) (V : Set (HSpace N)) (X : Set (HSpace n)) (U : Set (HSpace 1))
    (F : C(HSpace N,HSpace n)) (P : C(HSpace N,HSpace 1)),
  Set.MapsTo F V X → Set.MapsTo P V U →
  ∀ L : Chain r (HSpace n) →ₗ[ℚ] ℚ, (∀ b, ChainIn X b → L (boundary r b) = 0) →
  let a: C(BarySimplex 1,BarySimplex (r+1)) :=
    ⟨_root_.stdSimplex.map (fun i: Fin 2 => (⟨i.val,by omega⟩: Fin (r+2))),
      _root_.stdSimplex.continuous_map _⟩
  let b: C(BarySimplex r,BarySimplex (r+1)) :=
    ⟨_root_.stdSimplex.map (fun i: Fin (r+1) => (⟨1+i.val,by omega⟩: Fin (r+2))),
      _root_.stdSimplex.continuous_map _⟩
  ∀ u : Chain (r+2) (HSpace N), ChainIn V u →
    ∃ v, ChainIn U v ∧ boundary 1 v =
      Finsupp.linearCombination ℚ (fun s: Simplex (r+1) (HSpace N) =>
        L (Finsupp.single (F.comp (s.comp b)) 1) • Finsupp.single (P.comp (s.comp a)) (1:ℚ))
          (boundary (r+1) u)

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R1.H2 := by
  intro geometry jump push n d X sx k j lo hi bound r B S c hc sc zc pc supported
    L closed nz D U α ca na K primitive
  obtain ⟨N,e,Y,F,P,small,points,proj,w,hw,fill,no⟩ :=
    geometry n d X sx k j lo hi bound c hc sc zc pc supported L closed nz
  refine ⟨N,e,Y,F,P,small,points,proj,?_⟩
  let V := fun i => Y ∩ P ⁻¹' U i
  let a : C(BarySimplex 1,BarySimplex (r+1)) :=
    ⟨_root_.stdSimplex.map (fun i: Fin 2 => (⟨i.val,by omega⟩: Fin (r+2))),
      _root_.stdSimplex.continuous_map _⟩
  let b : C(BarySimplex r,BarySimplex (r+1)) :=
    ⟨_root_.stdSimplex.map (fun i: Fin (r+1) => (⟨1+i.val,by omega⟩: Fin (r+2))),
      _root_.stdSimplex.continuous_map _⟩
  let T := Finsupp.linearCombination ℚ (fun s : Simplex (r+1) (HSpace N) =>
    L (Finsupp.single (F.comp (s.comp b)) 1) • Finsupp.single (P.comp (s.comp a)) (1:ℚ))
  have trace (i) : ∃ u, ChainIn (U i) u ∧ boundary 1 u = T w := by
    obtain ⟨u,hu,eq⟩ := fill i
    have into : Set.MapsTo F (V i) X := by
      intro x hx
      obtain ⟨z,_,_,_,_,hz,en,_⟩ := points x hx.1
      exact en.symm ▸ hz
    rw [← eq]
    exact push N n r _ _ _ F P into (fun _ h => h.2) L closed u hu
  have detect := jump α ca na K primitive (T w) trace no
  rintro ⟨G,hG,eq⟩
  have killed (i) : G i w = 0 := by
    obtain ⟨u,hu,eu⟩ := fill i
    rw [← eu]
    exact hG _ _ hu
  have read : ((K 0 - K 1).comp T) w = (G 0 - G 1) w := by
    apply on_eq
    intro s hs
    rw [eq s (hw s hs)]
    simp only [LinearMap.comp_apply,T,Finsupp.linearCombination_single,one_smul,
      map_smul,smul_eq_mul]
    exact mul_comm _ _
  apply detect
  change ((K 0 - K 1).comp T) w = 0
  rw [read,LinearMap.sub_apply,killed,killed,sub_self]

end OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1
