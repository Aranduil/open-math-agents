import OMAReductions.R_opg_ramsey_properties_of_cayley_graphs_R2
import Mathlib

-- Credit: @Cameron-Lyons

-- Credit: @longvvy
open scoped Pointwise
open Nat renaming mul_le_mul → mle, mul_le_mul_left → mL, mul_le_mul_right → mR, pow_le_pow_left → pL, log → nlg, lt_pow_succ_log_self → ltpl
open Fintype renaming card → fc, card_fin → cF
open Real renaming log → rlg
open Function
open Pi renaming single → sgl, single_apply → sgA
open Or renaming inl → oL, inr → oR
open Finset
open Finset renaming mem_filter → mF, mem_sdiff → mD, mem_image → mI, mem_biUnion → mB, mem_univ → mU, mem_insert → mA, mem_insert_self → iS, mem_singleton → mO, card_le_card → cLE, card_le_card_of_injOn → ci, card_image_of_injective → cIi, card_univ → cU, card_pos → cP, le_card_sdiff → cD, sub_mem_sub → subM, mem_sigma → mg, card_sigma → cSig
open Function renaming update_of_ne → upN, Injective → Inj
open SimpleGraph renaming isClique_iff → cli
private abbrev FS := Finset

namespace CayRam
open scoped Classical
noncomputable section
abbrev Z := ZMod
abbrev FT := Fintype
abbrev DE := DecidableEq
section
variable {p : ℕ} [Fact p.Prime] {I : Type} [FT I] [DE I]
abbrev BX (ι : Type) (q : ℕ) := FS (ι → Z q)
def lnB (A : BX I p) (i : I) (x : (I → Z p)) : FS (Z p) :=
  univ.filter λ a => update x i a ∈ A

def dnB (A : BX I p) (i : I) : BX I p :=
  univ.filter λ x => (x i).val < #(lnB A i x)

lemma inL {A : BX I p} {i : I} {x : (I → Z p)} {a : Z p} :
    a ∈ lnB A i x ↔ update x i a ∈ A := by simp [lnB]

lemma dl {A : BX I p} {i : I} {x : (I → Z p)} :
    x ∈ dnB A i ↔ (x i).val < #(lnB A i x) := by simp [dnB]

lemma eqL {i : I} {x y : (I → Z p)} (A : BX I p) (h : ∀ j, j ≠ i → x j = y j) :
    lnB A i x = lnB A i y := by
  ext a
  rw [inL, inL]
  apply iff_of_eq
  apply congrArg (· ∈ A)
  funext j
  by_cases hj : j = i
  · simp [hj]
  simp [hj, h j hj]

lemma cL (A : BX I p) (i : I) (x : (I → Z p)) :
    #(lnB (dnB A i) i x) = #(lnB A i x) := by
  let n := #(lnB A i x)
  have hn : n ≤ p := (card_le_univ _).trans_eq (ZMod.card p)
  have H : ∀ a, a ∈ lnB (dnB A i) i x ↔ (a : Z p).val < n := by
    intro a
    rw [inL, dl, update_self,
      eqL (i := i) (y := x) A (λ j hj => upN hj _ _)]
  change _ = n
  conv_rhs => rw [← card_range n]
  refine card_bij (λ a _ => a.val) (λ a ha => mem_range.2 ((H a).1 ha))
    (λ _ _ _ _ e => ZMod.val_injective p e) ?_
  intro b hb
  have hb' := mem_range.1 hb
  have eq := ZMod.val_natCast_of_lt (hb'.trans_le hn)
  exact ⟨b, (H _).2 (eq.trans_lt hb'), eq⟩

lemma dcR (A : BX I p) (i : I) : #(dnB A i) = #A := by
  let f (x : (I → Z p)) := update x i 0
  let T := univ.image f
  have eq (B : BX I p) : #B = ∑ x ∈ T, #(lnB B i x) := by
    rw [card_eq_sum_card_fiberwise (s := B) (t := T) (f := f)
      (λ x _ => mem_image_of_mem _ (mU x))]
    refine sum_congr rfl ?_
    intro x hx
    obtain ⟨y, _, rfl⟩ := mI.1 hx
    have aux (z : (I → Z p)) (h : f z = f y) : update (f y) i (z i) = z := by
      rw [← h]
      simp [f]
    refine card_bij (λ z _ => z i) (λ z hz => inL.2 ?_) ?_ ?_
    · rw [aux z (mF.1 hz).2]
      exact (mF.1 hz).1
    · intro z hz w hw e
      exact (aux z (mF.1 hz).2).symm.trans
        ((congrArg (update (f y) i) e).trans (aux w (mF.1 hw).2))
    · intro a ha
      exact ⟨_, mF.2 ⟨inL.1 ha, by simp [f]⟩, by simp⟩
  rw [eq (dnB A i), eq A]
  exact sum_congr rfl λ x _ => cL A i x

def atB (A : BX I p) (J : FS I) : Prop :=
  ∀ x ∈ A, ∀ j ∈ J, ∀ a : Z p, a.val ≤ (x j).val → update x j a ∈ A

lemma clB {A : BX I p} {J : FS I} (h : atB A J) (i : I) :
    atB (dnB A i) (insert i J) := by
  intro x hx j hj a ha
  rw [dl] at hx ⊢
  by_cases e : j = i
  · subst j
    rw [update_self, eqL (i := i) (y := x) A
      (λ k hk => upN hk _ _)]
    exact ha.trans_lt hx
  rw [upN (Ne.symm e)]
  refine hx.trans_le (cLE ?_)
  intro b hb
  rw [inL, update_comm e]
  exact h _ (inL.1 hb) j ((mA.1 hj).resolve_left e) a
    (by rwa [upN e])

def mix (J : FS I) (x y : (I → Z p)) : (I → Z p) :=
  λ i => if i ∈ J then x i + y i else x i - y i

def cvB (A D : BX I p) (J : FS I) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, (∀ j ∈ J, x j = 0 ∨ y j = 0) → mix J x y ∈ D

lemma dcB {A D : BX I p} {J : FS I} (h : cvB A D J)
    {i : I} (hi : i ∉ J) : cvB (dnB A i) (dnB D i) (insert i J) := by
  intro x hx y hy dis
  rw [dl] at hx hy ⊢
  let z := mix (insert i J) x y
  have aux (a) (ha : a ∈ lnB A i x) (b) (hb : b ∈ lnB A i y) :
      a - b ∈ lnB D i z := by
    have H := h _ (inL.1 ha) _ (inL.1 hb) (by
      intro k hk
      have e : k ≠ i := by rintro rfl; contradiction
      simpa [e] using dis k (mem_insert_of_mem hk))
    rw [inL]
    convert H using 1
    funext k
    by_cases e : k = i
    · simp [mix, e, hi]
    simp [mix, z, e]
  change (z i).val < #(lnB D i z)
  have zi : z i = x i + y i := by simp [z, mix]
  rcases dis i (iS ..) with he | he
  · obtain ⟨a, ha⟩ := cP.1 ((Nat.zero_le _).trans_lt hx)
    rw [zi, he, zero_add]
    exact hy.trans_le (ci (a - ·) (λ b hb => aux a ha b hb)
      (λ _ _ _ _ eq => sub_right_inj.1 eq))
  obtain ⟨b, hb⟩ := cP.1 ((Nat.zero_le _).trans_lt hy)
  rw [zi, he, add_zero]
  exact hx.trans_le (ci (· - b) (λ a ha => aux a ha b hb)
    (λ _ _ _ _ eq => sub_left_inj.1 eq))

def axB (A : BX I p) : Prop :=
  (0 : (I → Z p)) ∈ A ∧ ∀ j : I, sgl j (1 : Z p) ∈ A

lemma dax {A : BX I p} (h : axB A) (i : I) : axB (dnB A i) := by
  have keep (x : (I → Z p)) (hx : x ∈ A) (e : x i = 0) : x ∈ dnB A i := by
    rw [dl, e, ZMod.val_zero]
    exact cP.2 ⟨x i, inL.2 (by simpa using hx)⟩
  refine ⟨keep 0 h.1 rfl, λ j => ?_⟩
  by_cases e : i = j
  · subst j
    rw [dl, Pi.single_eq_same, ZMod.val_one]
    apply lt_of_not_ge
    intro hh
    have aux : (1 : Z p) = 0 := card_le_one.1 hh 1 (inL.2 (by simpa [sgl] using h.2 i))
      0 (inL.2 (by simpa [sgl] using h.1))
    exact one_ne_zero aux
  exact keep _ (h.2 j) (Pi.single_eq_of_ne e _)

lemma cpr (A : BX I p) (hA : axB A) (J : FS I) :
    ∃ B D : BX I p, #B = #A ∧ #D = #(A - A) ∧ axB B ∧
      atB B J ∧ atB D J ∧ cvB B D J := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨A, A - A, rfl, rfl, hA, by simp [atB], by simp [atB], ?_⟩
    intro x hx y hy _
    have e : mix ∅ x y = x - y := by ext; simp [mix]
    exact e.symm ▸ subM hx hy
  | @insert i J hi ih =>
    obtain ⟨B,D,b,d,a,c,f,g⟩ := ih
    exact ⟨dnB B i, dnB D i, (dcR B i).trans b, (dcR D i).trans d, dax a i,
      clB c i, clB f i, dcB g hi⟩

def sB (x : (I → Z p)) := univ.filter λ i => x i ≠ 0

omit [DE I] in
lemma ms {x : (I → Z p)} {i : I} : i ∈ sB x ↔ x i ≠ 0 := by simp [sB]

def vec (p : ℕ) [Fact p.Prime] (U : FS I) : I → Z p :=
  λ i => if i ∈ U then 1 else 0

lemma vs (U : FS I) : sB (vec p U) = U := by
  ext
  simp [sB, vec]

lemma shr {A : BX I p} (h : atB A univ) {x : (I → Z p)} (hx : x ∈ A)
    {U : FS I} (hu : U ⊆ sB x) : vec p U ∈ A := by
  suffices ∀ J : FS I, (λ i => if i ∈ J then vec p U i else x i) ∈ A by
    simpa using this univ
  intro J
  induction J using Finset.induction_on with
  | empty => simpa
  | @insert i J hi ih =>
    have hle : (vec p U i).val ≤ (x i).val := by
      by_cases e : i ∈ U
      · have hn := ms.1 (hu e)
        simp only [vec, if_pos e, ZMod.val_one]
        exact Nat.one_le_iff_ne_zero.2 (λ he => hn (ZMod.val_injective p
          (he.trans ZMod.val_zero.symm)))
      simp [vec, e]
    have hh := h _ ih i (mU _) (vec p U i) (by simpa [hi])
    convert hh using 1
    funext k
    by_cases e : k = i <;> simp [e]

lemma spr {A : BX I p} (h : atB A univ) {x : (I → Z p)} (hx : x ∈ A) :
    #(sB x) ≤ nlg 2 #A := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [← card_powerset]
  exact ci (vec p) (λ U hu => shr h hx (mem_powerset.1 hu))
    (λ U _ W _ e => by simpa [vs] using congrArg sB e)

lemma trP {X Y J : Type} [DE Y]
    (A : FS X) (D : FS Y) (L : X → FS J) (R : Y → FS J)
    (f : X → J → Y) (a b : ℕ)
    (hL : ∀ x ∈ A, a ≤ #(L x)) (hR : ∀ y ∈ D, #(R y) ≤ b)
    (hf : ∀ x ∈ A, ∀ j ∈ L x, f x j ∈ D ∧ j ∈ R (f x j))
    (hinj : ∀ j, Inj (λ x => f x j)) : #A * a ≤ #D * b := by
  calc
    _ ≤ #(A.sigma L) := by
      rw [cSig]
      simpa using sum_le_sum hL
    _ ≤ #(D.sigma R) := by
      refine ci (λ x => ⟨f x.1 x.2, x.2⟩) ?_ ?_
      · rintro ⟨x,j⟩ h
        exact mg.2 (hf _ (mg.1 h).1 _ (mg.1 h).2)
      rintro ⟨x,j⟩ _ ⟨y,k⟩ _ e
      have ej : j = k := congrArg (λ t : Σ _ : Y, J => t.2) e
      subst k
      have ex : x = y := hinj j (congrArg Sigma.fst e)
      rw [ex]
    _ ≤ _ := by
      rw [cSig]
      simpa using sum_le_sum hR

def nbr (A : BX I p) (i : I) : FS I :=
  univ.filter λ j => ∃ x ∈ A, i ∈ sB x ∧ j ∈ sB x

lemma mxu (x y : (I → Z p)) : mix univ x y = x + y := by funext i; simp [mix]

lemma mn {A : BX I p} {i j : I} :
    j ∈ nbr A i ↔ ∃ x ∈ A, i ∈ sB x ∧ j ∈ sB x := by simp [nbr]

lemma vecA {A D : BX I p} (c : cvB A D univ)
    {x : (I → Z p)} (hx : x ∈ A) {U : FS I} (hu : vec p U ∈ A) (hd : ∀ i ∈ U, i ∉ sB x) :
    x + vec p U ∈ D ∧ sB (x + vec p U) = sB x ∪ U := by
  have h := c _ hx _ hu (by
    intro i _
    by_cases e : i ∈ U
    · exact oL (not_not.1 (mt ms.2 (hd _ e)))
    exact oR (by simp [vec,e]))
  constructor
  · simpa only [mxu] using h
  ext i
  by_cases e : i ∈ U
  · have H : x i = 0 := not_not.1 (mt ms.2 (hd _ e))
    simp [ms, vec, e, H]
  simp [ms, vec, e]

lemma hiB {A D : BX I p} (c : cvB A D univ)
    (ca : atB A univ) (cd : atB D univ)
    (H : FS I) (l k : ℕ) (ha : nlg 2 #A ≤ l) (hd : nlg 2 #D ≤ l)
    (hh : l + k ≤ #H) (hdeg : ∀ i ∈ H, l + k ≤ #(nbr A i)) :
    #A * (k*k) ≤ #D * (l*l) := by
  let L (x : (I → Z p)) := (H \ sB x).sigma (λ i => nbr A i \ sB x)
  let R (z : (I → Z p)) := (sB z).sigma (λ _ => sB z)
  apply trP A D L R (λ x ij => x + vec p {ij.1, ij.2}) _ _
  · intro x hx
    have s := (spr ca hx).trans ha
    dsimp [L]
    rw [cSig]
    calc
      _ ≤ #(H \ sB x) * k := mR _ (by
        have := cD (sB x) H
        omega)
      _ ≤ _ := by
        rw [← smul_eq_mul, ← sum_const]
        refine sum_le_sum λ i hi => ?_
        have := hdeg i (mD.1 hi).1
        have := cD (sB x) (nbr A i)
        omega
  · intro z hz
    have s := (spr cd hz).trans hd
    simpa [R, cSig] using mle s s
  · rintro x hx ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := mg.1 hij
    obtain ⟨y,hy,ei,ej⟩ := mn.1 (mD.1 hj).1
    have hu : ({i,j} : FS I) ⊆ sB y := by
      intro t ht
      rcases mA.1 ht with rfl | h
      · exact ei
      exact (mO.1 h).symm ▸ ej
    obtain ⟨a,b⟩ := vecA c hx (shr ca hy hu) (by
      intro t ht
      rcases mA.1 ht with rfl | h
      · exact (mD.1 hi).2
      exact (mO.1 h).symm ▸ (mD.1 hj).2)
    exact ⟨a, by simp [R,b]⟩
  · exact λ _ _ _ e => add_right_cancel e

lemma low {A D : BX I p} (c : cvB A D univ) (a : axB A)
    (U : FS I) (k : ℕ) (hh : k ≤ #U) (hdeg : ∀ i ∈ U, #(nbr A i) + k ≤ #U) :
    #A * k ≤ #D * 2 := by
  let L (x : (I → Z p)) := U.filter λ j => j ∉ sB x ∧
    ((∀ i ∈ U, i ∉ sB x) ∨ ∃ i ∈ sB x, j ∉ nbr A i)
  let R (z : (I → Z p)) := U.filter λ j => ∃ x ∈ A, j ∈ L x ∧ sB z = sB x ∪ {j}
  apply trP A D L R (λ x j => x + vec p {j}) _ _
  · intro x hx
    by_cases h : ∀ i ∈ U, i ∉ sB x
    · exact hh.trans (cLE (λ j hj => mF.2 ⟨hj,h _ hj,oL h⟩))
    push Not at h
    obtain ⟨i,hi,ei⟩ := h
    have hsub : U \ nbr A i ⊆ L x := by
      intro j hj
      obtain ⟨u,v⟩ := mD.1 hj
      exact mF.2 ⟨u,λ w => v (mn.2 ⟨x,hx,ei,w⟩),oR ⟨_,ei,v⟩⟩
    have := hdeg _ hi
    have := cD (nbr A i) U
    exact le_trans (by omega) (cLE hsub)
  · intro z _
    by_cases h : (R z).Nonempty
    · obtain ⟨j,hj⟩ := h
      obtain ⟨_,x,_,hjx,eq⟩ := mF.1 hj
      have ej : j ∈ sB z := by simp [eq]
      rcases (mF.1 hjx).2.2 with h | ⟨i,hi,bad⟩
      · apply le_trans _ (show 1 ≤ 2 by decide)
        apply le_trans _ (card_singleton j).le
        apply cLE
        intro t ht
        obtain ⟨htU,y,_,_,ey⟩ := mF.1 ht
        have et : t ∈ sB z := by simp [ey]
        rw [eq, mem_union] at et
        exact et.resolve_left (h _ htU)
      · refine (cLE (t := {i,j}) ?_).trans card_le_two
        intro t ht
        obtain ⟨_,y,hy,_,ey⟩ := mF.1 ht
        by_contra hn
        have ei : i ∈ sB z := by simp [eq, hi]
        rw [ey] at ei ej
        simp only [mA, mO] at hn
        exact bad (mn.2 ⟨_,hy,(mem_union.1 ei).resolve_right
          (λ e => hn (oL (mO.1 e).symm)),
          (mem_union.1 ej).resolve_right (λ e => hn (oR (mO.1 e).symm))⟩)
    simp [not_nonempty_iff_eq_empty.1 h]
  · intro x hx j hj
    have he : vec p {j} = sgl j 1 := by ext i; simp [vec, sgA]
    obtain ⟨m,e⟩ := vecA c hx (show vec p {j} ∈ A from he.symm ▸ a.2 j)
      (by simpa using (mF.1 hj).2.1)
    exact ⟨m,mF.2 ⟨(mF.1 hj).1,_,hx,hj,e⟩⟩
  exact λ _ _ _ e => add_right_cancel e

lemma dbB {A : BX I p} (h : axB A)
    (large : #A * (nlg 2 #(A - A) + 1)^2 ≤ #(A - A)) :
    #A * fc I ≤ 32 * #(A - A) := by
  obtain ⟨B,D,hb,hd,ax,ca,cd,c⟩ := cpr A h univ
  rw [← hb, ← hd] at large ⊢
  let d := fc I
  let l := nlg 2 #D
  let k := d / 8
  change #B * d ≤ 32 * #D
  by_cases small : d ≤ 16 * (l + 1)^2
  · calc
      _ ≤ #B * (16 * (l+1)^2) := mL _ small
      _ = 16 * (#B * (l+1)^2) := by ring
      _ ≤ _ := by change #B * (l+1)^2 ≤ #D at large; omega
  have hk : (l + 1)^2 ≤ k := by omega
  have hl : l ≤ k := by nlinarith
  have hk' : 0 < k := by nlinarith
  have hkl : l*l ≤ k := by nlinarith
  have hdk : d ≤ 16*k := by omega
  have sub : B ⊆ D := by
    intro x hx
    simpa [mxu] using c x hx 0 ax.1 (λ j _ => oR rfl)
  let H := univ.filter λ i => 2*k ≤ #(nbr B i)
  suffices #B * k ≤ #D * 2 by
    calc
      _ ≤ #B * (16*k) := mL _ hdk
      _ = 16 * (#B*k) := by ring
      _ ≤ _ := by omega
  by_cases big : 2*k ≤ #H
  · have e := hiB c ca cd H l k (Nat.log_mono_right (cLE sub)) le_rfl
      (by omega) (λ i hi => by have := (mF.1 hi).2; omega)
    apply Nat.le_of_mul_le_mul_right _ hk'
    rw [Nat.mul_assoc, Nat.mul_assoc]
    exact e.trans (mL _ (by omega))
  let U := univ \ H
  have hu : 3*k ≤ #U := by
    have e := cD H univ
    rw [cU] at e
    change d - #H ≤ #U at e
    omega
  apply low c ax U k (by omega)
  intro i hi
  have e : ¬2*k ≤ #(nbr B i) := λ he =>
    (mD.1 hi).2 (mF.2 ⟨mU _,he⟩)
  omega

end
section
open Module
variable {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G] [FT G]
  {T : Type} [FT T] [DE T]

abbrev Qd (T : Type) := (T × T) × T × T

def rel (f : T → G) (q : Qd T) :=
  f q.1.1 - f q.1.2 = f q.2.1 - f q.2.2

def cfB (p : ℕ) [Fact p.Prime] (q : Qd T) : T → Z p :=
  (sgl q.1.1 1 - sgl q.1.2 1) - (sgl q.2.1 1 - sgl q.2.2 1)

def efB (p : ℕ) [Fact p.Prime] [Module (Z p) G] (f : T → G) :
    (T → Z p) →ₗ[Z p] G where
  toFun v := ∑ i, v i • f i
  map_add' x y := by simp [add_smul, sum_add_distrib]
  map_smul' c x := by simp [mul_smul, Finset.smul_sum]

variable [Module (Z p) G]
omit [FT G] in
lemma erB (f : T → G) (q : Qd T) :
    cfB p q ∈ LinearMap.ker (efB p f) ↔ rel f q := by
  have e (i : T) : efB p f (sgl i 1) = f i := by
    simp [efB, sgA, ite_smul]
  rw [LinearMap.mem_ker, cfB, map_sub, map_sub, map_sub, e, e, e, e, sub_eq_zero]
  rfl

omit [FT G] in
include p in
lemma lbB (o : T) :
    ∃ L : (T → G) → T → Qd T, ∀ f g, L f = L g → ∀ q, rel f q → rel g q := by
  have aux (f : T → G) : ∃ b : T → Qd T, (∀ i, rel f (b i)) ∧
      ∀ g : T → G, (∀ i, rel g (b i)) → ∀ q, rel f q → rel g q := by
    let v : {q // rel f q} → (T → Z p) := λ q => cfB p q.1
    obtain ⟨K,a,ha,hs,li⟩ := exists_linearIndependent' (Z p) v
    let _ := Fintype.ofInjective a ha
    have hc := li.fintype_card_le_finrank
    rw [Module.finrank_pi] at hc
    obtain ⟨e⟩ := Embedding.nonempty_of_card_le hc
    let b := extend e a (λ _ => (⟨((o,o),(o,o)),rfl⟩ : {q // rel f q}))
    refine ⟨λ i => (b i).1,λ i => (b i).2,?_⟩
    intro g hg q hq
    apply (erB (p := p) g q).mp
    have sub : Submodule.span (Z p) (Set.range (v ∘ a)) ≤ LinearMap.ker (efB p g) := by
      apply Submodule.span_le.2
      rintro _ ⟨i,rfl⟩
      apply (erB g (a i).1).mpr
      have hb : b (e i) = a i := e.injective.extend_apply _ _ _
      exact hb ▸ hg (e i)
    rw [hs] at sub
    exact sub (Submodule.subset_span (Set.mem_range.2 ⟨⟨q,hq⟩,rfl⟩))
  choose L hL h using aux
  exact ⟨L,λ f g e => h f g (e.symm ▸ hL g)⟩

variable [DE G]
def pts (f : T → G) := univ.image f
def dif (f : T → G) := pts f - pts f

omit [FT G] [DE T] in
lemma md {f : T → G} {x : G} :
    x ∈ dif f ↔ ∃ i j, f i - f j = x := by
  simp [dif,pts,mem_sub]

omit [DE T] in
include p in
lemma fbB (o : T) (S : FS (T → G)) (f : S)
    (fi : Inj f.1)
    (hs : ∀ g ∈ S, ∀ q, rel f.1 q → rel g q)
    (lg : fc T * (nlg 2 #(dif f.1) + 1)^2 ≤ #(dif f.1)) :
    ∃ r : ℕ, fc T * r ≤ 32 * #(dif f.1) ∧
      #S ≤ fc G ^ (r+1) := by
  let v : T → (S → G) := λ i g => g.1 i - g.1 o
  obtain ⟨K,a,ha,hs',li⟩ := exists_linearIndependent' (Z p) v
  let _ := Fintype.ofInjective a ha
  let W := Submodule.span (Z p) (Set.range (v ∘ a))
  have hw (i : T) : v i ∈ W := by
    unfold W
    rw [hs']
    exact Submodule.subset_span (Set.mem_range_self _)
  let w : T → W := λ i => ⟨v i, hw i⟩
  let b := Module.Basis.span li
  let u : T → K → Z p := λ i => b.equivFun (w i)
  have hu : Inj u := by
    intro i j h
    have eq : v i = v j := congrArg Subtype.val (b.equivFun.injective h)
    exact fi (sub_left_inj.1 (congrFun eq f))
  have ax : axB (pts u) := by
    constructor
    · have hh : w o = 0 := by ext; simp [w,v]
      exact mI.2 ⟨o,mU _,by simp [u,hh]⟩
    intro j
    have hj : w (a j) = b j := (Module.Basis.span_apply li j).symm
    apply mI.2
    refine ⟨a j,mU _,?_⟩
    funext k
    unfold u
    rw [hj, Module.Basis.equivFun_self, sgA, show (j = k) = (k = j) from propext eq_comm]
  have hc : #(pts u) = fc T := (cIi _ hu).trans cU
  have hdiff (i j k l : T) : u i - u j = u k - u l ↔ f.1 i - f.1 j = f.1 k - f.1 l := by
    simp only [u, ← map_sub, EmbeddingLike.apply_eq_iff_eq]
    constructor
    · intro e
      have h : v i - v j = v k - v l := congrArg Subtype.val e
      simpa [v] using congrFun h f
    intro e
    apply Subtype.ext
    change v i - v j = v k - v l
    funext g
    simpa [v] using (show g.1 i - g.1 j = g.1 k - g.1 l from
      hs _ g.2 ((i,j),(k,l)) e)
  have eq : #(dif u) = #(dif f.1) := by
    let pr (g : T → G) (z : T × T) := g z.1 - g z.2
    have w1 (x) (hx : x ∈ dif u) : ∃ z : T × T, u z.1 - u z.2 = x := by
      obtain ⟨i,j,e⟩ := md.1 hx
      exact ⟨(i,j),e⟩
    choose z hz using w1
    refine card_bij (λ x hx => pr f.1 (z x hx))
      (λ x hx => md.2 ⟨_,_,rfl⟩) ?_ ?_
    · intro x hx y hy h
      exact (hz x hx).symm.trans (((hdiff _ _ _ _).2 h).trans (hz y hy))
    intro y hy
    obtain ⟨i,j,rfl⟩ := md.1 hy
    have e : u i - u j ∈ dif u := md.2 ⟨_,_,rfl⟩
    exact ⟨_,e,(hdiff _ _ i j).1 (hz _ e)⟩
  change #(pts u - pts u) = _ at eq
  refine ⟨fc K,?_,?_⟩
  · rw [← hc,← eq] at lg ⊢
    exact dbB ax lg
  let F : S → (K → G) × G := λ g => (λ i => v (a i) g,g.1 o)
  have inj : Inj F := by
    intro g h e
    have eh : g.1 o = h.1 o := congrArg Prod.snd e
    have H (x : S → G) (hx : x ∈ W) : x g = x h := by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i,rfl⟩ := hx
        exact congrFun (congrArg Prod.fst e) i
      | zero => rfl
      | add x y _ _ ix iy => simp [ix,iy]
      | smul a x _ ix => simp [ix]
    apply Subtype.ext
    funext i
    simpa [v, eh] using H _ (hw i)
  simpa [Fintype.card_fun, pow_succ] using Fintype.card_le_of_injective F inj

end
section
variable {G : Type} [AddCommGroup G] [FT G] [DE G]

def gdB (M : FS G) := ∀ x ∈ M, -x ∈ M ∧ x+x ∉ M

def key (x : G) := ({x,-x} : FS G)
def tag (M : FS G) (x : G) := key (if x ∈ M then x+x else x)
abbrev Cn (G : Type) := FS G → Bool
def clr (M : FS G) (f : Cn G) (x : G) : Bool :=
  if x ∈ M then !(f (tag M x)) else f (tag M x)

omit [FT G] in
lemma symm {M : FS G} (h : gdB M) (f : Cn G) (x : G) :
    clr M f (-x) = clr M f x := by
  have neg : -x ∈ M ↔ x ∈ M :=
    ⟨λ e => neg_neg x ▸ (h _ e).1,λ e => (h _ e).1⟩
  have kk (z : G) : key (-z) = key z := by
    ext t
    simp [key, or_comm]
  by_cases hx : x ∈ M
  · simp only [clr,tag,neg,hx,if_true, ← neg_add,kk]
  simp only [clr,tag,neg,hx,if_false,kk]

abbrev diB (H : Type) [Add H] := Inj (λ x : H => x+x)
lemma exM (two : diB G)
    (three : ∀ x : G, x+x = -x → x = 0) :
    ∃ M : FS G, gdB M ∧ ∀ y : G, y ≠ 0 → y ∈ M ∨ y+y ∈ M ∨ (y+y)+(y+y) ∈ M := by
  obtain ⟨M,hM,hm⟩ := exists_max_image (univ.filter (λ M : FS G => gdB M)) card
    ⟨∅,mF.2 ⟨mU _,by simp [gdB]⟩⟩
  have h := (mF.1 hM).2
  refine ⟨M,h,?_⟩
  intro y hy
  by_contra! bad
  obtain ⟨h1,h2,h3⟩ := bad
  let x := y+y
  have hx : x ≠ 0 := λ e => hy (two (e.trans (zero_add 0).symm))
  have hx2 : x+x ≠ x := λ e => hx (by simpa using e)
  have hx3 : x+x ≠ -x := λ e => hx (three _ e)
  have aux : gdB (insert x (insert (-x) M)) := by
    intro z hz
    rcases mA.1 hz with e | hz
    · subst z
      exact ⟨by simp,by simp [hx2,hx3,show x+x ∉ M from h3]⟩
    rcases mA.1 hz with e | hz
    · subst z
      have hn : -(x+x) ∉ M := λ he => h3 (neg_neg (x+x) ▸ (h _ he).1)
      have hne : -(x+x) ≠ x := λ e => hx3 (neg_eq_iff_eq_neg.1 e)
      exact ⟨by simp,by rw [← neg_add]; simp only [mA, neg_inj, hne,hx2,hn, or_self,not_false_eq_true]⟩
    refine ⟨by simp [(h z hz).1],?_⟩
    have he : z+z ≠ x := λ e => h1 (two e ▸ hz)
    have hf : z+z ≠ -x := λ e => h1 (two (show -z + -z = y+y by
      rw [← neg_add, e, neg_neg]) ▸ (h _ hz).1)
    simp [he,hf,(h z hz).2]
  have e := hm _ (mF.2 ⟨mU _,aux⟩)
  exact (card_lt_card (show M ⊂ insert x (insert (-x) M) from
    ⟨λ z hz => by simp [hz],λ s => h2 (s (iS ..))⟩)).not_ge e

def mono (M D : FS G) (b : Bool) (f : Cn G) :=
  ∀ x ∈ D, x ≠ 0 → clr M f x = b

omit [FT G] in
lemma clh {M D : FS G} {b : Bool} {f : Cn G}
    (h : gdB M) (a : mono M D b f) (two : diB G)
    (x : G) (hx : x ≠ 0) (hx1 : x ∈ D) (hx2 : x+x ∈ D) : x ∉ M := by
  intro hm
  have h1 := a x hx1 hx
  have h2 := a (x+x) hx2 (λ e => hx (two (e.trans (zero_add 0).symm)))
  have e := h1.trans h2.symm
  simp [clr, tag, hm, (h _ hm).2] at e

def evB (M D : FS G) (b : Bool) : FS (Cn G) :=
  univ.filter (mono M D b)

lemma cost (M D : FS G) (b : Bool) (two : diB G) :
    ∃ q : ℕ, #D ≤ 4*q+1 ∧ #(evB M D b) * 2^q ≤ fc (Cn G) := by
  let W := D.erase 0
  let L := W.image (tag M)
  refine ⟨#L, ?_, ?_⟩
  · have e : #W ≤ 4 * #L := by
      apply card_le_mul_card_image
      intro s hs
      obtain ⟨x,_,rfl⟩ := mI.1 hs
      let y := if x ∈ M then x+x else x
      let B := W.filter λ z => tag M z = tag M x
      let a (z : G) := if z ∈ M then z+z else z
      have hj (z) (hz : z ∈ B) : a z ∈ key y := by
        have hh : key (a z) = key y := (mF.1 hz).2
        rw [← hh]
        exact iS ..
      have e1 : #(B.filter λ z => z ∈ M) ≤ 2 := by
        refine le_trans (ci a ?_ ?_) (show #(key y) ≤ 2 from card_le_two)
        · exact λ z hz => hj z (mF.1 hz).1
        intro z hz t ht he
        apply two
        simpa [a,(mF.1 hz).2,(mF.1 ht).2] using he
      have e2 : #(B.filter λ z => z ∉ M) ≤ 2 := by
        refine le_trans (ci a ?_ ?_) (show #(key y) ≤ 2 from card_le_two)
        · exact λ z hz => hj z (mF.1 hz).1
        intro z hz t ht he
        simpa [a,(mF.1 hz).2,(mF.1 ht).2] using he
      change #B ≤ 4
      have := card_filter_add_card_filter_not (s := B) (λ z => z ∈ M)
      omega
    have hw : #W = #D - 1 ∨ #W = #D := by
      by_cases h : (0 : G) ∈ D
      · exact oL (card_erase_of_mem h)
      exact oR (congrArg card (erase_eq_of_notMem h))
    omega
  let R (f : ↥(evB M D b)) (x : {x // x ∉ L}) := f.1 x.1
  have hinj : Inj R := by
    intro f g e
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ L
    · obtain ⟨z,hz,rfl⟩ := mI.1 hx
      obtain ⟨hn,hd⟩ := mem_erase.1 hz
      have eq := ((mF.1 f.2).2 z hd hn).trans
        ((mF.1 g.2).2 z hd hn).symm
      by_cases h : z ∈ M <;> simpa [clr,h] using eq
    exact congrFun e ⟨x,hx⟩
  have e := Fintype.card_le_of_injective R hinj
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
    Fintype.card_subtype, filter_mem_eq_inter, univ_inter] at e
  apply le_trans (mR _ e)
  rw [← pow_add, Nat.sub_add_cancel (card_le_univ L)]
  simp [Cn]

omit [FT G] in
lemma exB {M A : FS G} {b : Bool} {f : Cn G}
    (h : gdB M) (a : mono M (A-A) b f) (two : diB G)
    (hit : ∀ y : G, y ≠ 0 → y ∈ M ∨ y+y ∈ M ∨ (y+y)+(y+y) ∈ M)
    (ha : A.Nonempty) : #A ^ 10 ≤ #(A - A) ^ 9 := by
  let B := (1 : ℕ) • A - (2 : ℕ) • A
  have inside (x : G) (hx : x ∈ A) (y : G) (hy : y ∈ A) : y - (x+x) ∈ B := by
    simpa [B,two_nsmul] using (subM hy (add_mem_add hx hx))
  let F (w : G × G × G × G) :=
    (w.2.1 - (w.1+w.1), w.2.2.1 - (w.2.1+w.2.1), w.2.2.2 - (w.2.2.1+w.2.2.1))
  have bound : #(A ×ˢ A ×ˢ A ×ˢ A) ≤ #(B ×ˢ B ×ˢ B) := by
    apply ci F
    · rintro ⟨x,y,z,w⟩ hx
      simp only [mem_coe,mem_product] at hx
      exact mk_mem_product (inside _ hx.1 _ hx.2.1) (mk_mem_product
        (inside _ hx.2.1 _ hx.2.2.1) (inside _ hx.2.2.1 _ hx.2.2.2))
    rintro ⟨x,y,z,w⟩ hx ⟨u,v,r,s⟩ hu e
    simp only [mem_coe,mem_product] at hx hu
    simp only [F,Prod.mk.injEq] at e
    have step (y x v u : G) (he : y-(x+x) = v-(u+u)) :
        (x-u)+(x-u) = y-v := by
      calc
        _ = (y-v)-((y-(x+x))-(v-(u+u))) := by abel
        _ = _ := by rw [he,sub_self,sub_zero]
    have ey := step _ _ _ _ e.1
    have ez := step _ _ _ _ e.2.1
    have ew := step _ _ _ _ e.2.2
    have ne (y x : G) (e : x+x = y) (hn : x ≠ 0) : y ≠ 0 :=
      λ he => hn (two (e.trans (he.trans (zero_add 0).symm)))
    have eq : x-u = 0 := by
      by_contra hn
      have hy := ne _ _ ey hn
      have hz := ne _ _ ez hy
      have m1 := subM hx.1 hu.1
      have m2 := subM hx.2.1 hu.2.1
      have m3 := subM hx.2.2.1 hu.2.2.1
      have m4 := subM hx.2.2.2 hu.2.2.2
      have H := hit _ hn
      rw [ey,ez] at H
      exact H.elim (clh h a two _ hn m1 (ey.symm ▸ m2)) (λ he =>
        he.elim (clh h a two _ hy m2 (ez.symm ▸ m3)) (clh h a two _ hz m3 (ew.symm ▸ m4)))
    rw [eq,zero_add] at ey
    rw [← ey,zero_add] at ez
    rw [← ez,zero_add] at ew
    simp only [Prod.mk.injEq]
    exact ⟨sub_eq_zero.1 eq,sub_eq_zero.1 ey.symm,sub_eq_zero.1 ez.symm,sub_eq_zero.1 ew.symm⟩
  simp only [card_product] at bound
  have h1 : (#A : ℚ≥0)^4 ≤ (#B : ℚ≥0)^3 := by
    exact_mod_cast (show #A^4 ≤ #B^3 by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using bound)
  have h2 : (#B : ℚ≥0) ≤ (#(A-A) / #A : ℚ≥0)^3 * #A :=
    pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub ha A 1 2
  have h3 := h1.trans (pow_le_pow_left₀ (by positivity) h2 3)
  have hp : (0 : ℚ≥0) < #A := by exact_mod_cast cP.2 ha
  rw [mul_pow, ← pow_mul, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h3
  have hh : (#A : ℚ≥0)^10 ≤ (#(A-A) : ℚ≥0)^9 := by
    apply le_of_mul_le_mul_right _ (show (0 : ℚ≥0) < (#A : ℚ≥0)^3 by positivity)
    convert h3 using 1; ring
  exact_mod_cast hh

lemma thB : ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
    (1024 * (nlg 2 t + 1)^2)^9 ≤ t := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 18 (show (1 : ℝ) < 2 by norm_num)
  have e := (h.const_mul ((1024:ℝ)^9 * 2^18))
  rw [mul_zero] at e
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.1 (e.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨2^(n+1),λ t ht => ?_⟩
  let a := nlg 2 t
  have ha : n+1 ≤ a := Nat.le_log_of_pow_le (by decide) ht
  have b := hn a (by omega)
  change (1024:ℝ)^9 * 2^18 * ((a:ℝ)^18 / 2^a) < 1 at b
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at b
  have d : (1024 * (2*a)^2)^9 ≤ 2^a := by
    have h' : ((1024:ℝ)*(2*a)^2)^9 ≤ 2^a := by
      calc
        _ = (1024:ℝ)^9 * 2^18 * (a:ℝ)^18 := by ring
        _ ≤ _ := b.le
    exact_mod_cast h'
  have ht0 : 0 < t := (by positivity : 0 < 2^(n+1)).trans_le ht
  exact le_trans (pL (mL _
    (pL (show a+1 ≤ 2*a by omega) _)) _) (d.trans (Nat.pow_log_le_self 2 ht0.ne'))

lemma hvB {t m : ℕ} (ht : 0 < t)
    (ht' : (1024 * (nlg 2 t + 1)^2)^9 ≤ t)
    (he : t^10 ≤ m^9) (hm : m ≤ t*t) :
    1024 * (nlg 2 t + 1)^2 * t ≤ m ∧ t * (nlg 2 m + 1)^2 ≤ m := by
  let h := nlg 2 t + 1
  have b : 1024 * h^2 * t ≤ m := by
    apply (Nat.pow_le_pow_iff_left (by decide : 9 ≠ 0)).mp
    rw [mul_pow]
    exact (mR _ ht').trans (by rw [← pow_succ']; exact he)
  refine ⟨b,?_⟩
  have l : nlg 2 m + 1 ≤ 2*h := by
    have u : t < 2^h := ltpl (by decide) _
    have w : m < 2^(2*h) := hm.trans_lt (by
      rw [two_mul, pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt u u)
    exact Nat.log_lt_of_lt_pow (by rintro rfl; simp [ht.ne'] at he) w
  rw [Nat.mul_comm t]
  exact (mR t ((pL l 2).trans
    (by nlinarith : (2*h)^2 ≤ 1024*h^2))).trans b

lemma bdB {t m N q r : ℕ} (_ht : 0 < t)
    (htN : 1024 * (nlg 2 N + 1) ≤ t)
    (hm : 1024 * (nlg 2 t + 1)^2 * t ≤ m)
    (hr : t*r ≤ 32*m) (hq : m ≤ 4*q+1) :
    2 * ((t*t)*(t*t))^t * N^(r+1) < 2^q := by
  let h := nlg 2 t + 1
  let l := nlg 2 N + 1
  have ht' : 1024*l ≤ t := htN
  have ht0 : 1 ≤ h := Nat.succ_pos _
  have b : 1024*h*t ≤ m :=
    (mR t (mL 1024 (by nlinarith : h ≤ h^2))).trans hm
  have c : 1024*l*r ≤ 32*m := (mR r ht').trans hr
  have d : 1024*t ≤ m := (mR t (by omega : 1024 ≤ 1024*h)).trans b
  have z : 1 + (h+h+(h+h))*t + l*(r+1) < q := by
    rw [Nat.mul_succ]
    simp only [Nat.add_mul]
    rw [Nat.mul_assoc] at b c
    omega
  have h1 : t ≤ 2^h := (ltpl (by decide) t).le
  have h2 : N ≤ 2^l := (ltpl (by decide) N).le
  apply lt_of_le_of_lt _ (Nat.pow_lt_pow_right (by decide : 1 < 2) z)
  have h3 := mle h1 h1
  have hh := mle (mL 2
    (pL (mle h3 h3) t)) (pL h2 (r+1))
  rw [← pow_add, ← pow_add, ← pow_mul, ← pow_mul] at hh
  rw [pow_add 2 (1+_),pow_add 2 1,pow_one]
  exact hh

lemma mcB {X Y : Type} [DE Y] (U : FS X)
    (E : X → FS Y) (h : 0 < #(U.biUnion E)) :
    ∃ x ∈ U, #(U.biUnion E) ≤ #U * #(E x) := by
  obtain ⟨y,hy⟩ := cP.1 h
  obtain ⟨a,ha,_⟩ := mB.1 hy
  obtain ⟨x,hx,hm⟩ := exists_max_image U (λ x => #(E x)) ⟨a,ha⟩
  exact ⟨x,hx,card_biUnion_le_card_mul U E _ hm⟩

variable {p : ℕ} [Fact p.Prime] [Module (Z p) G]

include p in
lemma avB (M : FS G) (h : gdB M)
    (two : diB G)
    (hit : ∀ y : G, y ≠ 0 → y ∈ M ∨ y+y ∈ M ∨ (y+y)+(y+y) ∈ M)
    (t : ℕ) (ht : 0 < t)
    (htN : 1024 * (nlg 2 (fc G) + 1) ≤ t)
    (ht' : (1024 * (nlg 2 t + 1)^2)^9 ≤ t) :
    ∃ f : Cn G, ∀ b : Bool, ∀ g : Fin t → G, Inj g → ¬ mono M (dif g) b f := by
  let o : Fin t := ⟨0,ht⟩
  obtain ⟨L,hL⟩ := lbB (p := p) (G := G) o
  let P := Bool × (Fin t → Qd (Fin t))
  let U (x : P) : FS (Fin t → G) := univ.filter λ g => Inj g ∧ L g = x.2
  let E (x : P) (g : Fin t → G) := evB M (dif g) x.1
  let B (x : P) := (U x).biUnion (E x)
  by_contra! bad
  have hc : fc (Cn G) ≤ #(univ.biUnion B) := by
    rw [← cU]
    apply cLE
    intro f _
    obtain ⟨b,g,hg,hm⟩ := bad f
    exact mB.2 ⟨(b,L g),mU _,mB.2
      ⟨g,mF.2 ⟨mU _,hg,rfl⟩,mF.2 ⟨mU _,hm⟩⟩⟩
  have pos := Fintype.card_pos (α := Cn G)
  obtain ⟨x,_,hx⟩ := mcB univ B (pos.trans_le hc)
  have pb : 0 < #(B x) := by
    by_contra! e
    have z := pos.trans_le (hc.trans hx)
    rw [Nat.eq_zero_of_le_zero e, mul_zero] at z
    exact lt_irrefl _ z
  obtain ⟨g,hg,hb⟩ := mcB (U x) (E x) pb
  have pe : 0 < #(E x g) := by
    by_contra! e
    have z := pb.trans_le hb
    rw [Nat.eq_zero_of_le_zero e, mul_zero] at z
    exact lt_irrefl _ z
  obtain ⟨f,hf⟩ := cP.1 pe
  obtain ⟨inj,lg⟩ := (mF.1 hg).2
  have cg : #(pts g) = t := by
    rw [pts,cIi _ inj, cU, cF]
  have he : t^10 ≤ #(dif g)^9 := by
    have a := exB (A := pts g) (f := f) (b := x.1) h (mF.1 hf).2 two hit
      (cP.1 (cg.symm ▸ ht))
    rwa [cg] at a
  have hm : #(dif g) ≤ t*t := by
    exact (card_sub_le (s := pts g) (t := pts g)).trans_eq (by rw [cg])
  obtain ⟨m1,m2⟩ := hvB ht ht' he hm
  have hs : ∀ u ∈ U x, ∀ q, rel g q → rel u q :=
    λ u hu => hL _ _ (lg.trans (mF.1 hu).2.2.symm)
  obtain ⟨r,hr,hu⟩ := fbB (p := p) o (U x) ⟨g,hg⟩ inj hs (by
    rw [cF]
    exact m2)
  rw [cF] at hr
  obtain ⟨q,hq,hcost⟩ := cost M (dif g) x.1 two
  have cardP : #(univ : FS P) = 2 * ((t*t)*(t*t))^t := by
    simp [P,Qd]
  have strict : #(univ : FS P) * #(U x) < 2^q := by
    rw [cardP]
    exact (mL _ hu).trans_lt (bdB ht htN m1 hr hq)
  have bnd := (hc.trans hx).trans (mL _ hb)
  rw [← Nat.mul_assoc] at bnd
  apply (lt_irrefl (fc (Cn G)))
  exact (bnd.trans_lt (Nat.mul_lt_mul_of_pos_right strict pe)).trans_le
    (by rw [Nat.mul_comm]; exact hcost)

lemma blB (N a : ℕ) (hn : 2 ≤ N) :
    ((a + 1024 * (nlg 2 N + 1) : ℕ) : ℝ) ≤
      (2 * (a : ℝ) + 4096) * rlg N := by
  have hr : (2 : ℝ) ≤ N := by exact_mod_cast hn
  have h2 : 1/2 < rlg 2 := by linarith [Real.log_two_gt_d9]
  have hN := Real.log_le_log (by norm_num) hr
  have hL : (nlg 2 N : ℝ) * rlg 2 ≤ rlg N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by
      exact_mod_cast Nat.pow_log_le_self 2 (show N ≠ 0 by omega))
  have hh : (nlg 2 N : ℝ) ≤ 2 * rlg N := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (nlg 2 N)]
  have hA : (a : ℝ) ≤ 2 * a * rlg N := by
    nlinarith [Nat.cast_nonneg (α := ℝ) a]
  push_cast
  linarith

omit [FT G] in
lemma esB {t : ℕ} {M : FS G} {f : Cn G}
    (h : ∀ b : Bool, ∀ g : Fin t → G, Inj g → ¬ mono M (dif g) b f)
    (s : FS G) (b : Bool)
    (hm : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → clr M f (x-y) = b) : #s ≤ t := by
  by_contra! ht
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le
    (show fc (Fin t) ≤ fc s by simpa using ht.le)
  let g : Fin t → G := λ i => (e i).1
  apply h b g (λ _ _ h' => e.injective (Subtype.ext h'))
  intro x hx hn
  obtain ⟨i,j,rfl⟩ := md.1 hx
  exact hm _ (e i).2 _ (e j).2 (sub_ne_zero.1 hn)

omit [FT G] [DE G] in
include p in
lemma isB (hp : 5 ≤ p) (m : ℕ) (h : 0 < m) (hm : m < 5) :
    Inj (λ x : G => m • x) := by
  have hu : (m : Z p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt h (by omega)
  have e : Inj (λ x : G => (m : Z p) • x) :=
    (isUnit_iff_ne_zero.2 hu).smul_bijective.1
  simpa only [Nat.cast_smul_eq_nsmul] using e

end
end
end CayRam

open CayRam OMA.S_opg_ramsey_properties_of_cayley_graphs

theorem OMA.solution : OMA.R_opg_ramsey_properties_of_cayley_graphs_R2.H2 := by
  classical
  obtain ⟨a,ha⟩ := thB
  refine ⟨2 * (a : ℝ) + 4096,?_⟩
  intro p hp hp5 G _ _ hn hex
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Module (Z p) G := AddCommGroup.zmodModule hex
  have two : diB G := by
    simpa only [two_nsmul] using isB (G := G) hp5 2 (by decide) (by decide)
  have three (x : G) (hx : x+x = -x) : x = 0 := by
    apply isB (G := G) hp5 3 (by decide) (by decide)
    change (3 : ℕ) • x = (3 : ℕ) • (0 : G)
    rw [show (3 : ℕ) = 2+1 from rfl, add_smul, one_smul, two_nsmul,hx,neg_add_cancel,
      smul_zero]
  obtain ⟨M,hM,hit⟩ := exM two three
  let t := a + 1024 * (nlg 2 (fc G) + 1)
  obtain ⟨f,hf⟩ := avB (p := p) M hM two hit t (by unfold t; omega)
    (by unfold t; omega) (ha _ (by unfold t; omega))
  let S : Set G := {x | clr M f x = true}
  have hs (x : G) : -x ∈ S ↔ x ∈ S := by simp [S,CayRam.symm hM]
  have bnd : (t : ℝ) ≤ (2 * (a : ℝ) + 4096) * rlg (fc G) :=
    blB _ a hn
  refine ⟨S,λ x hx => (hs x).2 hx,?_,?_⟩
  · intro s h
    apply le_trans _ bnd
    apply Nat.cast_le.2
    apply esB hf s true
    intro x hx y hy hxy
    have e := (cli _).1 h hx hy hxy
    rw [cayley,SimpleGraph.fromRel_adj] at e
    rcases e.2 with he | he
    · exact he
    exact (hs _).1 (by rw [neg_sub]; exact he)
  intro s h
  apply le_trans _ bnd
  apply Nat.cast_le.2
  apply esB hf s false
  intro x hx y hy hxy
  apply Bool.eq_false_iff.2
  intro he
  apply (SimpleGraph.isIndepSet_iff _).1 h hx hy hxy
  rw [cayley, SimpleGraph.fromRel_adj]
  exact ⟨hxy,oL he⟩
