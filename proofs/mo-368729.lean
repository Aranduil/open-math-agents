import OMAStatements.S_mo_368729

/-!
# A signed matrix reduction for the permutohedron graph

Pair orientations form a Boolean cube. Its Walsh characters split the adjacency
matrix into signed blocks, and permuting the pair labels conjugates any two
blocks of the same weight. The roots then give the eigenvalues with their
algebraic multiplicities. This is a concrete instance of the character method
for regular graph lifts.
-/

noncomputable section
namespace AdjacentSpectrum
open OMA.S_mo_368729
open scoped Classical

def flip {m u : ℕ} (h : Bits m) : Label m u ≃ Label m u :=
  let f : Label m u → Label m u := Sum.map (fun a => (a.1,a.2 ^^ h a.1)) id
  have hf : ∀ a, f (f a) = a := by rintro (⟨p,b⟩|r) <;> simp [f]
  ⟨f,f,hf,hf⟩

def oriented {m u n : ℕ} (x : Arrangement m u n) (h : Bits m) : Arrangement m u n :=
  (flip h).trans x

def orient {m u n : ℕ} (x : Arrangement m u n) : Bits m :=
  fun p => decide (x (.inl (p,true)) < x (.inl (p,false)))

theorem normal_pos {m u n : ℕ} (x : Arrangement m u n) (a : Label m u) :
    oriented x (orient x) a = canonicalPos x a := by
  rcases a with ⟨p,b⟩ | r
  · by_cases h : x (.inl (p,true)) < x (.inl (p,false)) <;> cases b <;>
      simp [oriented,flip,orient,canonicalPos,h,le_of_lt,le_of_not_gt]
  · rfl

def normal {m u n : ℕ} (x : Arrangement m u n) : Shape m u n :=
  ⟨oriented x (orient x),fun p => by
    rw [normal_pos,normal_pos]
    exact min_lt_max.2 (x.injective.ne (by simp))⟩

theorem oriented_twice {m u n : ℕ} (x : Arrangement m u n) (h : Bits m) :
    oriented (oriented x h) h = x :=
  Equiv.ext fun a => congrArg x ((flip h).symm_apply_apply a)

def encode {m u n : ℕ} : Arrangement m u n ≃ Shape m u n × Bits m where
  toFun x := (normal x,orient x)
  invFun r := oriented r.1.val r.2
  left_inv x := oriented_twice x (orient x)
  right_inv := fun ⟨q,h⟩ => by
    have e : orient (oriented q.val h) = h := funext fun p => by
      have := q.property p
      cases e : h p <;> simp [orient,oriented,flip,e,this,this.le]
    exact Prod.ext (Subtype.ext (by simp [normal,e,oriented_twice])) e

def combine {m : ℕ} (h k : Bits m) : Bits m := fun i => h i ^^ k i

def bitSign (a b : Bool) : ℂ := if a && b then -1 else 1

def character {m : ℕ} (s h : Bits m) : ℂ := ∏ i, bitSign (s i) (h i)

theorem encode_oriented {m u n : ℕ} (x : Arrangement m u n) (h : Bits m) :
    encode (oriented x h) = (normal x,combine (orient x) h) := by
  refine encode.eq_symm_apply.1 (Equiv.ext fun a => ?_)
  rcases a with ⟨p,b⟩|r
  · cases e : orient x p <;> cases f : h p <;> cases b <;>
      simp [encode,normal,oriented,flip,combine,e,f]
  · rfl

theorem character_symm {m : ℕ} (s h : Bits m) : character s h = character h s := by
  simp only [character,bitSign,Bool.and_comm]

theorem orthogonal {m : ℕ} (s t : Bits m) :
    ∑ h : Bits m, character s h * character t h = (if s=t then (2:ℂ)^m else 0) := by
  have e : ∀ a b, ∑ c, bitSign a c * bitSign b c = if a=b then (2:ℂ) else 0 := by
    rintro (_|_) (_|_) <;> norm_num [bitSign]
  simp only [character,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i c => bitSign (s i) c * bitSign (t i) c)]
  simp only [e,Fintype.prod_ite_zero,funext_iff]
  simp

theorem sign_at {m u n : ℕ} (s : Bits m) (q : Shape m u n) (i : Fin (n-1)) :
    character (orient (step q.val i)) s = signAt s q i := by
  refine Finset.prod_congr rfl fun p _ => ?_
  have := q.property p
  have e : orient (step q.val i) p = true ↔
      q.val (.inl (p,false)) = leftPos n i ∧ q.val (.inl (p,true)) = rightPos n i := by
    simp only [orient,step,adjacent,leftPos,rightPos,Equiv.trans_apply,Equiv.swap_apply_def,decide_eq_true_eq,Fin.ext_iff]
    split_ifs <;> simp only [Fin.lt_def] <;> omega
  simp [bitSign,e,and_assoc]

theorem representative_eq {m u n : ℕ} (t : Finset (Fin m)) :
    (smallMatrix (u:=u) (n:=n) (subsetSign t)).charpoly = (representative m u n t.card).charpoly := by
  obtain ⟨π,h⟩ := Equiv.Perm.exists_map_finset_eq t (firstSet m t.card)
    (by simpa [firstSet] using t.card_le_univ)
  let f : Equiv.Perm (Label m u) := (π.prodCongr (.refl Bool)).sumCongr (.refl _)
  let g : Shape m u n ≃ Shape m u n :=
    (f.symm.equivCongr (.refl _)).subtypeEquiv fun _ => π.forall_congr_right.symm
  have hs : subsetSign t = subsetSign (firstSet m t.card) ∘ π := by
    funext p
    simp [subsetSign,← h]
  rw [representative,hs,← Matrix.charpoly_reindex g.symm]
  congr 1
  ext q r
  simp only [smallMatrix,Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine if_congr ?_ (by unfold signAt; exact Fintype.prod_equiv π _ _ fun _ => rfl) rfl
  refine (forall_congr' fun a => ?_).trans (f.forall_congr_right
    (q := fun a => canonicalPos (step q.val i) a = r.val a))
  rcases a with ⟨p,_|_⟩|_ <;> rfl

theorem compressed {m u n : ℕ} (l : Label m u ≃ Fin n) :
    (adjacency n).charpoly = ∏ k ∈ Finset.range (m+1),
      (representative m u n k).charpoly ^ Nat.choose m k := by
  let w : Word n ≃ Arrangement m u n := (Equiv.inv _).trans (l.symm.equivCongr (.refl _))
  let e := w.trans encode
  let F : Matrix (Shape m u n × Bits m) (Shape m u n × Bits m) ℂ :=
    Matrix.of fun a b => if a.1=b.1 then character a.2 b.2 else 0
  let B := Matrix.blockDiagonal (smallMatrix (m:=m) (u:=u) (n:=n))
  have key : (adjacency n).submatrix e.symm e.symm * F = F * B := by
    ext ⟨q,h⟩ ⟨r,s⟩
    have R : (F * B) (q,h) (r,s) = character h s * smallMatrix s q r := by
      simp [F,B,Matrix.mul_apply,Matrix.blockDiagonal_apply,Fintype.sum_prod_type]
    have A : ∀ v x : Word n, adjacency n v x = ∑ i, if neighbor i v = x then 1 else 0 := by
      intro v x
      refine Eq.trans ?_
        (Fintype.sum_ite_eq_ite_exists (neighbor · v = x) (fun i j a b => ?_) 1).symm
      · simp only [adjacency,Matrix.of_apply]
        congr
      have c := v.injective (Equiv.congr_fun (a.trans b.symm) (leftPos n i))
      simp only [adjacent,Equiv.swap_apply_left,Equiv.swap_apply_def] at c
      split_ifs at c <;> simp [leftPos,rightPos,Fin.ext_iff] at * <;> omega
    rw [R,Matrix.mul_apply,← e.sum_comp,smallMatrix,Matrix.of_apply,Finset.mul_sum]
    simp only [Matrix.submatrix_apply,e.symm_apply_apply,A,Finset.sum_mul,ite_mul,one_mul,zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have t : ∀ v, w (neighbor i v) = step (w v) i := fun _ => Equiv.ext fun _ => rfl
    have u : w (e.symm (q,h)) = oriented q.val h := by simp [e]; rfl
    have k : e (neighbor i (e.symm (q,h))) = (normal (step q.val i),combine (orient (step q.val i)) h) := by
      rw [← encode_oriented,Equiv.trans_apply,t,u]
      rfl
    have c : normal (step q.val i) = r ↔ ∀ a,canonicalPos (step q.val i) a = r.val a := by
      simp [Subtype.ext_iff,Equiv.ext_iff,normal,normal_pos]
    have d : character (combine (orient (step q.val i)) h) s = signAt s q i * character h s := by
      rw [← sign_at]
      simp only [character,← Finset.prod_mul_distrib,combine]
      exact Finset.prod_congr rfl fun p _ => by
        cases orient (step q.val i) p <;> cases h p <;> cases s p <;> simp [bitSign]
    simp [F,k,c,d,mul_comm]
  have hF : F * F = (2:ℂ)^m • 1 := by
    ext ⟨q,h⟩ ⟨r,s⟩
    simp only [F,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.of_apply,ite_mul,zero_mul,
      Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    simp_rw [mul_ite,mul_zero,Finset.sum_ite_irrel,Finset.sum_const_zero,character_symm _ s,orthogonal]
    by_cases c : q=r <;> simp [c,Matrix.one_apply]
  have hd : IsUnit F.det := Matrix.isUnit_det_of_right_inverse (B := ((2:ℂ)^m)⁻¹ • F) (by
    rw [Matrix.mul_smul,hF,inv_smul_smul₀ (by simp)])
  have h : (F * B * F⁻¹).charpoly = B.charpoly := Matrix.charpoly_units_conj (F.nonsingInvUnit hd) B
  rw [← key,Matrix.mul_nonsing_inv_cancel_right F _ hd] at h
  have hB : B.charpoly = ∏ s, (smallMatrix (m:=m) (u:=u) (n:=n) s).charpoly := by
    simp only [Matrix.charpoly,← Matrix.det_blockDiagonal]
    congr 1
    ext ⟨q,a⟩ ⟨r,b⟩
    by_cases c : a=b <;>
      simp [B,Matrix.charmatrix_apply,Matrix.blockDiagonal_apply,Matrix.diagonal_apply,c]
  have b : Function.Bijective (subsetSign (m:=m)) :=
    ⟨fun a b c => Finset.ext fun p => by simpa [subsetSign] using congrFun c p,
      fun s => ⟨Finset.univ.filter (s ·),funext fun p => by simp [subsetSign]⟩⟩
  rw [(Matrix.charpoly_reindex e (adjacency n)).symm.trans h,hB,← Fintype.prod_bijective _ b _ _ fun _ => rfl,
    ← Finset.powerset_univ,Finset.prod_powerset,Finset.card_univ,Fintype.card_fin]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [representative_eq]
  simpa using Finset.prod_powersetCard k (Finset.univ : Finset (Fin m)) fun j => (representative m u n j).charpoly

end AdjacentSpectrum

open AdjacentSpectrum OMA.S_mo_368729 Classical in
theorem OMA.solution : type_of% @OMA.S_mo_368729.main := by
  intro n
  dsimp only
  let l : Label (n/2) (n%2) ≃ Fin n := Fintype.equivOfCardEq (by simp; omega)
  have hn := (adjacency n).charpoly_monic.ne_zero
  have hr : (adjacency n).charpoly.roots = calculated (n/2) (n%2) n := by
    rw [compressed l,Polynomial.roots_prod _ _ (compressed l ▸ hn)]
    simp only [Polynomial.roots_pow,calculated]
  refine ⟨?_,compressed l,hr,fun z => ?_⟩
  · simpa [Fintype.card_perm] using
      (Fintype.card_congr ((l.symm.equivCongr (.refl (Fin n))).trans encode)).symm
  · rw [← hr,Polynomial.mem_roots hn,Matrix.mem_spectrum_iff_isRoot_charpoly]
