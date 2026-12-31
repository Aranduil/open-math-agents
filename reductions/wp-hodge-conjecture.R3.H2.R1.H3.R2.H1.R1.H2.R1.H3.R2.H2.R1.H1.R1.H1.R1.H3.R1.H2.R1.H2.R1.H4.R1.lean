import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Mirror tests on one-dimensional summands
Credit: @Zihanbubu

The first input asks for functoriality on supported classes and the
proportionality of all ambient caps to one nonzero class. The second
sees one rank-at-most-one projection in each layer, commuting with all
ambient cuts. It tests only which layers occur. No inverse or rank
comparison of ambient spaces is postulated.

An endpoint that cannot be extended supplies a separating functional
and hence a forbidden interval projector. Low endpoints extend across
the middle and high endpoints must vanish. The resulting inverse powers
are inserted in a telescoping weighted sum. D is not constrained on
degree zero and the proof never applies a descent law in that degree.
-/

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
open OMA.S_wp_hodge_conjecture Set Module Submodule
open Finsupp (single)

def H1 : Prop :=
  ∀ n p T, SmoothProj n (2*p+1) T →
  let E := HSpace n
  let B := fun j => span ℚ {c : Chain (2*j) E |
    ∃ b, ChainIn T b ∧ boundary (2*j) b = c}
  let A := fun j => span ℚ {c : Chain (2*j) E |
    ∃ Z ⊆ T, SmallSupport n j Z ∧ ChainIn Z c ∧ IsCycle c}
  let V := fun j => (A j).map (B j).mkQ
  let Q := fun j => Chain (2*j) E ⧸ B j
  let face := fun (a b : ℕ) (u : ℕ → ℕ) (h : ∀ i : Fin (a+1), u i < b+1) =>
    (⟨stdSimplex.map (fun i : Fin (a+1) =>
      (⟨u i, h i⟩ : Fin (b+1))),
      stdSimplex.continuous_map _⟩ : C(BarySimplex a,BarySimplex b))
  let P := {x : E | ∃ z, z ≠ 0 ∧ projPt z = x}
  let cap := fun j (β : Dual ℚ (Chain 2 E)) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*j+2) E =>
      let v := fun k u h => single (s.comp (face k _ u h)) (1:ℚ)
      β (v 2 id (by intro i; dsimp; omega)) •
        v (2*j) (2+·) (by intro i; omega))
  let G := ∀ i, Q i
  let I := fun k => LinearMap.single ℚ Q k
  let S := fun k => (V k).map (I k)
  ∀ α : Dual ℚ (Chain 2 E),
    (∀ b, ChainIn P b → α (boundary 2 b) = 0) →
    (∃ c, ChainIn P c ∧ IsCycle c ∧ α c ≠ 0) →
  ∀ D : Module.End ℚ G,
    (∀ k, ∀ c : Chain (2*(k+1)) E,
      D (I (k+1) ((B (k+1)).mkQ c)) = I k ((B k).mkQ (cap k α c))) →
  (∀ k, ∀ x ∈ S (k+1), D x ∈ S k) ∧
  (∀ β : Dual ℚ (Chain 2 E), (∀ b, ChainIn P b → β (boundary 2 b) = 0) →
  ∀ F : Module.End ℚ G,
    (∀ k, ∀ c : Chain (2*(k+1)) E,
      F (I (k+1) ((B (k+1)).mkQ c)) = I k ((B k).mkQ (cap k β c))) →
    ∃ q : ℚ, ∀ k, 0 < k → ∀ v ∈ S k, F v = q • D v)

def H2 : Prop :=
  ∀ n p T, SmoothProj n (2*p+1) T →
  let E := HSpace n
  let B := fun j => span ℚ {c : Chain (2*j) E |
    ∃ b, ChainIn T b ∧ boundary (2*j) b = c}
  let A := fun j => span ℚ {c : Chain (2*j) E |
    ∃ Z ⊆ T, SmallSupport n j Z ∧ ChainIn Z c ∧ IsCycle c}
  let V := fun j => (A j).map (B j).mkQ
  let Q := fun j => Chain (2*j) E ⧸ B j
  let face := fun (a b : ℕ) (u : ℕ → ℕ) (h : ∀ i : Fin (a+1), u i < b+1) =>
    (⟨stdSimplex.map (fun i : Fin (a+1) =>
      (⟨u i, h i⟩ : Fin (b+1))),
      stdSimplex.continuous_map _⟩ : C(BarySimplex a,BarySimplex b))
  let P := {x : E | ∃ z, z ≠ 0 ∧ projPt z = x}
  let cap := fun j (β : Dual ℚ (Chain 2 E)) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*j+2) E =>
      let v := fun k u h => single (s.comp (face k _ u h)) (1:ℚ)
      β (v 2 id (by intro i; dsimp; omega)) •
        v (2*j) (2+·) (by intro i; omega))
  let G := ∀ i, Q i
  let I := fun k => LinearMap.single ℚ Q k
  let S := fun k => (V k).map (I k)
  let d := 2*p+1
  ∀ (y : ℕ → G) (f : ℕ → Dual ℚ G),
    (∀ k ≤ d, y k ∈ S k) →
    (∀ k ≤ d, y k = 0 ∨ f k (y k) = 1) →
    (∀ β : Dual ℚ (Chain 2 E), (∀ b, ChainIn P b → β (boundary 2 b) = 0) →
  ∀ F : Module.End ℚ G,
    (∀ k, ∀ c : Chain (2*(k+1)) E,
      F (I (k+1) ((B (k+1)).mkQ c)) = I k ((B k).mkQ (cap k β c))) →
    ∀ k < d, ∀ v ∈ S (k+1), f (k+1) v • F (y (k+1)) = f k (F v) • y k) →
    ∀ k ≤ d, y k ≠ 0 → y (d-k) ≠ 0

section
variable {G : Type} [AddCommGroup G] [Module ℚ G]
variable (d : ℕ) (S : ℕ → Submodule ℚ G) (D : Module.End ℚ G)
variable (down : ∀ k, ∀ x ∈ S (k+1), D x ∈ S k)
variable (test : ∀ (y : ℕ → G) (f : ℕ → Dual ℚ G),
    (∀ k ≤ d, y k ∈ S k) →
    (∀ k ≤ d, y k = 0 ∨ f k (y k) = 1) →
    (∀ k < d, ∀ v ∈ S (k+1), f (k+1) v • D (y (k+1)) = f k (D v) • y k) →
    ∀ k ≤ d, y k ≠ 0 → y (d-k) ≠ 0)

include down in
lemma descend_segment (k m : ℕ) (x : G) (h : x ∈ S (k+m)) :
    (D ^ m) x ∈ S k := by
  induction m generalizing x with
  | zero => simpa using h
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply]
    exact ih _ (down (k+m) _ h)

-- An unextendible string splits off a rank-one summand in every occupied layer.
include down test in
lemma extend_segment (a r : ℕ) (top : a+r ≤ d) (unbalanced : 2*a+r ≠ d)
    (x : G) (hx : x ∈ S (a+r)) (bottom : a = 0 ∨ (D ^ (r+1)) x = 0)
    (live : (D ^ r) x ≠ 0) :
    a+r < d ∧ ∃ z ∈ S (a+(r+1)), (D ^ (r+1)) z = (D ^ r) x := by
  classical
  by_contra bad
  let M : Submodule ℚ G :=
    if a+r < d then (S (a+(r+1))).map (D ^ (r+1)) else ⊥
  have nx : M.mkQ ((D ^ r) x) ≠ 0 := by
    rw [ne_eq, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    by_cases b : a+r < d
    · rw [show M = (S (a+(r+1))).map (D ^ (r+1)) by simp only [M,if_pos b]]
      exact fun h => bad ⟨b,Submodule.mem_map.mp h⟩
    · rw [show M = ⊥ by simp only [M,if_neg b], Submodule.mem_bot]
      exact live
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one ℚ nx
  let L := φ.comp M.mkQ
  have one : L ((D ^ r) x) = 1 := hφ
  have vanish (b : a+r < d) (z : G) (hz : z ∈ S (a+(r+1))) :
      L ((D ^ (r+1)) z) = 0 := by
    have h : (D ^ (r+1)) z ∈ M := by
      rw [show M = (S (a+(r+1))).map (D ^ (r+1)) by simp only [M,if_pos b]]
      exact ⟨z,hz,rfl⟩
    have e : M.mkQ ((D ^ (r+1)) z) = 0 := by
      rwa [← LinearMap.mem_ker,Submodule.ker_mkQ]
    change φ (M.mkQ _) = 0
    rw [e,map_zero]
  let y : ℕ → G := fun k => if a ≤ k ∧ k ≤ a+r then (D ^ (a+r-k)) x else 0
  let f : ℕ → Dual ℚ G := fun k =>
    if a ≤ k ∧ k ≤ a+r then L.comp (D ^ (k-a)) else 0
  have mem (k : ℕ) (_ : k ≤ d) : y k ∈ S k := by
    by_cases b : a ≤ k ∧ k ≤ a+r
    · simp only [y,if_pos b]
      apply descend_segment S D down
      rwa [show k+(a+r-k)=a+r by omega]
    · simp [y,b]
  have normalized (k : ℕ) (_ : k ≤ d) : y k = 0 ∨ f k (y k) = 1 := by
    by_cases b : a ≤ k ∧ k ≤ a+r
    · right
      simp only [f,y,if_pos b,LinearMap.comp_apply]
      rw [← Module.End.mul_apply,← pow_add,show k-a+(a+r-k)=r by omega,one]
    · left; simp [y,b]
  have sync (k : ℕ) (hk : k < d) (v : G) (hv : v ∈ S (k+1)) :
      f (k+1) v • D (y (k+1)) = f k (D v) • y k := by
    by_cases lo : a ≤ k ∧ k ≤ a+r
    · by_cases hi : a ≤ k+1 ∧ k+1 ≤ a+r
      · simp only [f,y,if_pos lo,if_pos hi,LinearMap.comp_apply]
        have h1 : (D ^ (k+1-a)) v = (D ^ (k-a)) (D v) := by
          rw [← Module.End.mul_apply,← pow_succ,show k+1-a=k-a+1 by omega]
        have h2 : D ((D ^ (a+r-(k+1))) x) = (D ^ (a+r-k)) x := by
          rw [← Module.End.mul_apply,← pow_succ',show a+r-(k+1)+1=a+r-k by omega]
        rw [h1,h2]
      · have h : L ((D ^ (k-a)) (D v)) = 0 := by
          rw [← Module.End.mul_apply,← pow_succ,show k-a=r by omega]
          exact vanish (by omega) v (by rwa [show a+(r+1)=k+1 by omega])
        simp only [f,y,if_pos lo,if_neg hi,LinearMap.comp_apply,h,map_zero,
          LinearMap.zero_apply,zero_smul]
    · by_cases hi : a ≤ k+1 ∧ k+1 ≤ a+r
      · have b : D ((D ^ (a+r-(k+1))) x) = 0 := by
          rw [← Module.End.mul_apply,← pow_succ',show a+r-(k+1)=r by omega]
          exact bottom.resolve_left (by omega)
        simp only [f,y,if_neg lo,if_pos hi,b,smul_zero]
      · simp only [f,y,if_neg lo,if_neg hi,map_zero,smul_zero]
  have left : y a ≠ 0 := by
    simpa only [y,if_pos (show a ≤ a ∧ a ≤ a+r by omega),show a+r-a=r by omega] using live
  have right : y (a+r) ≠ 0 := by
    have nx' : x ≠ 0 := fun z => live (by rw [z,map_zero])
    simpa only [y,if_pos (show a ≤ a+r ∧ a+r ≤ a+r by omega),Nat.sub_self,
      pow_zero,Module.End.one_apply] using nx'
  have reflected := test y f mem normalized sync
  by_cases b : 2*a+r < d
  · exact reflected a (by omega) left (by simp only [y,if_neg (by omega : ¬ (a ≤ d-a ∧ d-a ≤ a+r))])
  · exact reflected (a+r) top right
      (by simp only [y,if_neg (by omega : ¬ (a ≤ d-(a+r) ∧ d-(a+r) ≤ a+r))])

include down test in
lemma lift_bottom (a : ℕ) (b : G) (hb : b ∈ S a) (bot : a = 0 ∨ D b = 0)
    (m : ℕ) (h : 2*a+m ≤ d) : ∃ z ∈ S (a+m), (D ^ m) z = b := by
  by_cases zero : b = 0
  · exact ⟨0,(S _).zero_mem,by rw [map_zero,zero]⟩
  induction m with
  | zero => exact ⟨b,hb,by simp⟩
  | succ m ih =>
    obtain ⟨x,hx,e⟩ := ih (by omega)
    have z : a = 0 ∨ (D ^ (m+1)) x = 0 := by
      rw [pow_succ',Module.End.mul_apply,e]
      exact bot
    obtain ⟨_,y,hy,f⟩ := extend_segment d S D down test a m (by omega) (by omega)
      x hx z (by rw [e]; exact zero)
    exact ⟨y,hy,f.trans e⟩

include down test in
lemma fill_layer (a m : ℕ) (h : 2*a+m=d) (x : G) (hx : x ∈ S a) :
    ∃ z ∈ S (a+m), (D ^ m) z = x := by
  induction a generalizing m x with
  | zero => exact lift_bottom d S D down test 0 x hx (Or.inl rfl) m h.le
  | succ a ih =>
    obtain ⟨z,hz,e⟩ := ih (m+2) (by omega) (D x) (down a _ hx)
    have y : (D ^ (m+1)) z ∈ S (a+1) := by
      apply descend_segment S D down
      rwa [show a+1+(m+1)=a+(m+2) by omega]
    have eq : D (x - (D ^ (m+1)) z) = 0 := by
      rw [map_sub,← Module.End.mul_apply,← pow_succ',e,sub_self]
    obtain ⟨b,hb,g⟩ := lift_bottom d S D down test (a+1) _ ((S _).sub_mem hx y)
      (Or.inr eq) m h.le
    refine ⟨b+D z,(S _).add_mem hb (down _ _ ?_),?_⟩
    · rwa [show a+1+m+1=a+(m+2) by omega]
    · rw [map_add,g,← Module.End.mul_apply,← pow_succ,sub_add_cancel]

include down test in
lemma no_high_bottom (a r : ℕ) (top : a+r ≤ d) (high : d < 2*a+r)
    (x : G) (hx : x ∈ S (a+r)) (bot : (D ^ (r+1)) x = 0) :
    (D ^ r) x = 0 := by
  by_contra live
  have cont (i : ℕ) : a+(r+i) ≤ d ∧ ∃ z ∈ S (a+(r+i)), (D ^ (r+i)) z = (D ^ r) x := by
    induction i with
    | zero => exact ⟨top,x,hx,rfl⟩
    | succ i ih =>
      obtain ⟨b,z,hz,e⟩ := ih
      have m : (D ^ (r+i+1)) z = 0 := by
        rw [pow_succ',Module.End.mul_apply,e,← Module.End.mul_apply,← pow_succ',bot]
      obtain ⟨l,u,hu,f⟩ := extend_segment d S D down test a (r+i) b (by omega) z hz
        (Or.inr m) (by rw [e]; exact live)
      exact ⟨by omega,u,hu,f.trans e⟩
  have := (cont (d+1)).1
  omega

include down test in
lemma upper_faithful (a m : ℕ) (h : 2*a+m=d) :
    Set.InjOn (⇑(D ^ m)) (S (a+m)) := by
  have kill (x : G) (hx : x ∈ S (a+m)) (t : ℕ) (ht : t ≤ m)
      (e : (D ^ t) x = 0) : x = 0 := by
    induction t with
    | zero => simpa using e
    | succ t ih =>
      apply ih (by omega)
      exact no_high_bottom d S D down test (a+m-t) t (by omega) (by omega) x
        (by rwa [show a+m-t+t=a+m by omega]) e
  intro x hx y hy e
  exact sub_eq_zero.mp (kill _ ((S _).sub_mem hx hy) m le_rfl (by rw [map_sub,e,sub_self]))

include down test in
lemma inverse_layers :
    ∃ A : ℕ → Module.End ℚ G, ∀ j : ℕ, 2*j ≤ d →
      (∀ x, A j x ∈ S (d-j)) ∧
      (∀ x ∈ S j, (D ^ (d-2*j)) (A j x) = x) ∧
      (∀ x ∈ S (d-j), A j ((D ^ (d-2*j)) x) = x) := by
  classical
  have get (j : ℕ) : ∃ U : Module.End ℚ G, 2*j ≤ d →
      (∀ x, U x ∈ S (d-j)) ∧
      (∀ x ∈ S j, (D ^ (d-2*j)) (U x) = x) ∧
      (∀ x ∈ S (d-j), U ((D ^ (d-2*j)) x) = x) := by
    by_cases b : 2*j ≤ d
    · let m := d-2*j
      let W := S (d-j)
      let F := (D ^ m).domRestrict W
      have hi : Set.InjOn (⇑(D ^ m)) W := by
        have h := upper_faithful d S D down test j m (by unfold m; omega)
        rw [show j+m=d-j by unfold m; omega] at h
        exact h
      have inj : Function.Injective F := by
        intro v w h
        exact Subtype.ext (hi v.property w.property h)
      let U : Module.End ℚ G := W.subtype.comp F.leftInverse
      have left (x : G) (hx : x ∈ W) : U ((D ^ m) x) = x := by
        let v : W := ⟨x,hx⟩
        exact congrArg (fun y : W => y.val)
          (LinearMap.leftInverse_apply_of_inj (f := F) (LinearMap.ker_eq_bot.mpr inj) v)
      refine ⟨U,fun _ => ⟨fun x => (F.leftInverse x).property,?_,left⟩⟩
      intro x hx
      obtain ⟨v,hv,rfl⟩ := fill_layer d S D down test j m (by unfold m; omega) x hx
      rw [show j+m=d-j by unfold m; omega] at hv
      change (D ^ m) (U ((D ^ m) v)) = _
      rw [left v hv]
    · exact ⟨0,fun h => (b h).elim⟩
  choose A h using get
  exact ⟨A,h⟩


-- A weighted inverse sum. The interior terms cancel, leaving just one endpoint.
include down test in
lemma raise_mirror (odd : ∃ p : ℕ, d = 2*p+1)
    (J : ℕ → Module.End ℚ G)
    (pr : ∀ k, ∀ x ∈ S k, J k x = x ∧ ∀ t ≠ k, J t x = 0) :
    ∃ R : Module.End ℚ G, ∀ k : ℕ, 0 < k → k < d → ∀ x ∈ S k,
      R x ∈ S (k+1) ∧ D (R x) = R (D x) + ((d:ℚ)-2*k) • x := by
  classical
  obtain ⟨p,hp⟩ := odd
  obtain ⟨A,hA⟩ := inverse_layers d S D down test
  let F : ℕ → ℕ → Module.End ℚ G := fun k t =>
    ((d:ℚ)-2*t) • (D ^ (d-(k+t+1)) * (A t * D ^ (k-t)))
  let U : ℕ → Module.End ℚ G := fun k =>
    ∑ t ∈ Finset.range (min (k+1) (d-k)), F k t
  have rise (k : ℕ) (x : G) : U k x ∈ S (k+1) := by
    simp only [U,LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro t ht
    rw [Finset.mem_range] at ht
    simp only [F, LinearMap.smul_apply, Module.End.mul_apply]
    apply Submodule.smul_mem
    apply descend_segment S D down
    rw [show k+1+(d-(k+t+1))=d-t by omega]
    exact (hA t (by omega)).1 _
  have cancel (k t : ℕ) (ht : t ≤ k) (hb : k+t+2 ≤ d) (x : G) :
      D (F (k+1) t x) = F k t (D x) := by
    have a (v : G) : D ((D ^ (d-(k+1+t+1))) v) = (D ^ (d-(k+t+1))) v := by
      rw [← Module.End.mul_apply,← pow_succ',show d-(k+1+t+1)+1=d-(k+t+1) by omega]
    have b : (D ^ (k+1-t)) x = (D ^ (k-t)) (D x) := by
      rw [← Module.End.mul_apply,← pow_succ,show k+1-t=k-t+1 by omega]
    simp only [F,LinearMap.smul_apply,Module.End.mul_apply,map_smul,a,b]
  have comm (k : ℕ) (hk : k+1 < d) (x : G) (hx : x ∈ S (k+1)) :
      D (U (k+1) x) = U k (D x) + ((d:ℚ)-2*((k+1:ℕ):ℚ)) • x := by
    simp only [U,LinearMap.sum_apply,map_sum]
    by_cases lo : 2*(k+1) < d
    · rw [show min (k+1+1) (d-(k+1))=k+1+1 by omega,
        show min (k+1) (d-k)=k+1 by omega,Finset.sum_range_succ]
      apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl
        intro t ht
        rw [Finset.mem_range] at ht
        exact cancel k t (by omega) (by omega) x
      · simp only [F,LinearMap.smul_apply,Module.End.mul_apply,Nat.sub_self,pow_zero,
          Module.End.one_apply,map_smul]
        rw [← Module.End.mul_apply,← pow_succ',
          show d-(k+1+(k+1)+1)+1=d-2*(k+1) by omega,
          (hA (k+1) lo.le).2.1 x hx]
    · let j := d-(k+1)
      have balanced : d = k+1+j := by unfold j; omega
      have high : 2*j ≤ d := by omega
      have endpt : F k j (D x) = -(((d:ℚ)-2*((k+1:ℕ):ℚ)) • x) := by
        have ex : x ∈ S (d-j) := by rwa [show d-j=k+1 by omega]
        have w : (d:ℚ)-2*j = -((d:ℚ)-2*((k+1:ℕ):ℚ)) := by
          have hq : (d:ℚ) = (k:ℚ)+1+j := by exact_mod_cast balanced
          push_cast
          linarith
        simp only [F,LinearMap.smul_apply,Module.End.mul_apply,
          show d-(k+j+1)=0 by omega,pow_zero,Module.End.one_apply]
        have hh : (D ^ (k-j)) (D x) = (D ^ (d-2*j)) x := by
          rw [← Module.End.mul_apply,← pow_succ,show k-j+1=d-2*j by omega]
        rw [hh,(hA j high).2.2 x ex,w,neg_smul]
      rw [show min (k+1+1) (d-(k+1))=j by omega,
        show min (k+1) (d-k)=j+1 by omega,Finset.sum_range_succ,endpt,add_assoc,neg_add_cancel,add_zero]
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mem_range] at ht
      exact cancel k t (by omega) (by omega) x
  let R : Module.End ℚ G := ∑ k ∈ Finset.range d, (U k).comp (J k)
  have select (k : ℕ) (hk : k < d) (x : G) (hx : x ∈ S k) : R x = U k x := by
    simp only [R,LinearMap.sum_apply,LinearMap.comp_apply]
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
    · rw [(pr k x hx).1]
    · intro t _ ne
      rw [(pr k x hx).2 t ne,map_zero]
  refine ⟨R,?_⟩
  intro k pos hk x hx
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [select _ hk _ hx,select a (by omega) _ (down a x hx)]
  exact ⟨rise _ _,comm a hk x hx⟩
end


theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
  intro line mirror n p T smooth E B A V Q face P cap G I S α closed nonzero D acts
  let d := 2*p+1
  obtain ⟨down,scaled⟩ := line n p T smooth α closed nonzero D acts
  have test (y : ℕ → G) (f : ℕ → Dual ℚ G) (inside : ∀ k ≤ d, y k ∈ S k)
      (norm : ∀ k ≤ d, y k = 0 ∨ f k (y k) = 1)
      (sync : ∀ k < d, ∀ v ∈ S (k+1), f (k+1) v • D (y (k+1)) = f k (D v) • y k) :
      ∀ k ≤ d, y k ≠ 0 → y (d-k) ≠ 0 := by
    apply mirror n p T smooth y f inside norm
    intro β cβ F cf k hk v hv
    obtain ⟨q,e⟩ := scaled β cβ F cf
    have u := congrArg (fun w : G => q • w) (sync k hk v hv)
    rw [e (k+1) (by omega) _ (inside _ hk),e (k+1) (by omega) _ hv,map_smul,smul_comm (f (k+1) v) q,
      smul_eq_mul,← smul_smul]
    exact u
  let J : ℕ → Module.End ℚ G := fun k => (I k).comp (LinearMap.proj k)
  have pr (k : ℕ) (x : G) (hx : x ∈ S k) : J k x = x ∧ ∀ t ≠ k, J t x = 0 := by
    obtain ⟨v,_,rfl⟩ := hx
    constructor
    · change I k ((I k v) k) = I k v
      simp [I]
    intro t ne
    change I t ((I k v) t) = 0
    simp [I,ne]
  obtain ⟨R,hR⟩ := raise_mirror d S D down test ⟨p,rfl⟩ J pr
  refine ⟨R,?_⟩
  intro k hk b x hx
  simpa only [d,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using hR k hk b x hx


end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1

