import OMAStatements.S_mo_334371
import Mathlib

-- Problem: mo-334371
-- Upstream: https://mathoverflow.net/questions/334371
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux_mo_334371
open OMA.S_mo_334371

instance (A : DGA) (n : Nat) : AddCommGroup (A.Carrier n) :=
  { @AddGroup.ofLeftAxioms _ ⟨A.add n⟩ ⟨A.neg n⟩ ⟨A.zero n⟩ (A.add_assoc n) (A.zero_add n) (A.add_left_neg n) with
    add_comm := A.add_comm n, nsmul := dgaNatMul A n, nsmul_zero := fun _ => rfl, nsmul_succ := fun _ _ => rfl }

variable {A B : DGA}

lemma central (p : Nat) {n : Nat} (x : A.Carrier n) : A.mul n 0 x (dgaNatUnit A p) = p • x :=
  (map_nsmul (AddMonoidHom.mk' (A.mul n 0 x) (A.mul_add_left n 0 x)) p A.one).trans (congrArg _ (A.mul_one n x))

lemma leftMul (p : Nat) {n : Nat} (x : A.Carrier n) : A.mul 0 n (dgaNatUnit A p) x = p • A.mul 0 n A.one x :=
  map_nsmul (AddMonoidHom.mk' (A.mul 0 n · x) (A.mul_add_right 0 n · · x)) p A.one

lemma squareCycle {p : Nat} {x : A.Carrier 1} (hx : A.diff 0 x = dgaNatUnit A p) :
    IsCycle A 2 (A.mul 1 1 x x) :=
  (A.diff_mul_succ 0 0 x x).trans (by
    rw [hx, leftMul, central, show A.mul 0 1 A.one x = x from A.one_mul 1 x]; exact add_neg_cancel (p • x))

lemma transfer {p : Nat} (hv : HasVanishingH1 A) {x y : A.Carrier 1}
    (hx : A.diff 0 x = dgaNatUnit A p) (hy : A.diff 0 y = dgaNatUnit A p)
    (hb : IsBoundary A 2 (A.mul 1 1 y y)) : IsBoundary A 2 (A.mul 1 1 x x) := by
  obtain ⟨t, ht⟩ := hv (x - y) ((map_sub (AddMonoidHom.mk' (A.diff 0) (A.diff_add 0)) x y).trans
    (sub_eq_zero.2 (hx.trans hy.symm)))
  have h₁ : A.diff 2 (A.mul 2 1 t y) = A.mul 1 1 (A.diff 1 t) y + p • t :=
    (A.diff_mul_succ 1 0 t y).trans (by rw [hy, central]; rfl)
  have h₂ : A.diff 2 (A.mul 1 2 x t) = p • t + -A.mul 1 1 x (A.diff 1 t) :=
    (A.diff_mul_succ 0 1 x t).trans (by rw [hx, leftMul, show A.mul 0 2 A.one t = t from A.one_mul 2 t]; rfl)
  obtain ⟨z, hz⟩ := hb
  refine ⟨A.add 3 (A.add 3 z (A.mul 2 1 t y)) (A.neg 3 (A.mul 1 2 x t)), ?_⟩
  rw [A.diff_add, A.diff_add, A.diff_neg, hz, h₁, h₂,
    show x = A.add 1 (A.diff 1 t) y from eq_add_of_sub_eq ht.symm, A.mul_add_left, A.mul_add_right,
    A.mul_add_right]
  change (_ : A.Carrier 2) + (_ + _) + -(_ + -(_ + _)) = _ + _ + (_ + _)
  abel

lemma mapUnit (f : DGAHom A B) (p : Nat) : f.toFun 0 (dgaNatUnit A p) = dgaNatUnit B p :=
  (map_nsmul (AddMonoidHom.mk' (f.toFun 0) (f.map_add 0)) p A.one).trans (congrArg _ f.map_one)

lemma invariant (p : Nat) (f : DGAHom A B) (hq : IsQuasiIso f) (hv : HasVanishingH1 B) :
    HasNonzeroModPSquare A p ↔ HasNonzeroModPSquare B p := by
  have mapped (x : A.Carrier 1) (hx : A.diff 0 x = dgaNatUnit A p) :
      B.diff 0 (f.toFun 1 x) = dgaNatUnit B p := by
    rw [← f.map_diff, hx, mapUnit]
  refine ⟨fun ⟨x, hx, hn⟩ => ⟨_, mapped x hx, fun hb =>
    hn (hq.2 2 _ (squareCycle hx) (by rw [f.map_mul 1 1 x x]; exact hb))⟩, fun ⟨y, hy, hn⟩ => ?_⟩
  obtain ⟨x, hx⟩ := hq.2 0 (dgaNatUnit A p) trivial ⟨y, hy.trans (mapUnit f p).symm⟩
  exact ⟨x, hx, fun ⟨z, hz⟩ => hn (transfer hv hy (mapped x hx)
    ⟨f.toFun 3 z, by rw [← f.map_diff, hz, f.map_mul 1 1 x x]⟩)⟩

lemma zig (p : Nat) (A B : DGA) (h : DGAZigZagEquiv A B) :
    HasNonzeroModPSquare A p ↔ HasNonzeroModPSquare B p := by
  induction h with
  | refl => rfl
  | fwd f hq _ hv _ ih => exact (invariant p f hq hv).trans ih
  | bwd f hq hv _ _ ih => exact (invariant p f hq hv).symm.trans ih

variable (p : Nat) (hp : 2 ≤ p)

lemma killUnit (k : Nat) : dgaNatUnit (dgaKillP p) k = (k : Int) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (· + (1 : Int)) ih

lemma fpUnit : dgaNatUnit (dgaFp p hp) p = (dgaFp p hp).zero 0 :=
  (congrArg (· • (dgaFp p hp).one) ((Nat.card_congr (⟨FpElem.val, (⟨·, fun h => absurd rfl h⟩), fun _ => rfl, fun _ => rfl⟩ :
    (dgaFp p hp).Carrier 0 ≃ Fin p)).trans (Nat.card_fin p))).symm.trans card_nsmul_eq_zero'

lemma oddKill (k : Nat) (a : Int) (h : IsCycle (dgaKillP p) (2*k+1) a)
    (hp' : 2 ≤ p) : a = 0 := by
  simp [IsCycle, dgaKillP, killPDiff, Nat.add_mod] at h
  omega

lemma formalOne (x : FormalElem p 1) : (dgaFormal p hp).zero 1 = x := by
  obtain ⟨⟨v, _⟩, h⟩ := x
  obtain rfl : v = 0 := h rfl
  rfl

lemma padCast (k n : Nat) :
    ((show OMA.S_mo_334371.PadicInt p from ringNatCast (padicRing p hp) k).coeff n).val =
      k % p^(n+1) := by
  induction k with
  | zero => exact (Nat.zero_mod _).symm
  | succ k ih => exact (congrArg (fun a => (a + 1 % p^(n+1)) % p^(n+1)) ih).trans (Nat.add_mod k 1 _).symm

lemma padNonzero (k : Nat) :
    ringNatCast (padicRing p hp) (p^k) ≠ (padicRing p hp).zero := by
  intro h
  have e := padCast p hp (p^k) k
  rw [h, Nat.mod_eq_of_lt (Nat.pow_lt_pow_succ hp)] at e
  exact (Nat.pow_pos (by omega : 0 < p)).ne e

def projection : OMA.S_mo_334371.RingHom (padicRing p hp) (fpRing p hp) where
  toFun x := ⟨(x.coeff 0).val, by simpa using (x.coeff 0).isLt⟩
  map_zero := rfl
  map_one := Fin.ext ((congrArg (1 % ·) (pow_one p)).trans (Nat.mod_eq_of_lt hp))
  map_add _ _ := Fin.ext (congrArg (_ % ·) (pow_one p))
  map_mul _ _ := Fin.ext (congrArg (_ % ·) (pow_one p))

lemma homCast {A B : RingObj} (f : OMA.S_mo_334371.RingHom A B) (k : Nat) :
    f.toFun (ringNatCast A k) = ringNatCast B k := by
  induction k with
  | zero => exact f.map_zero
  | succ k ih => rw [ringNatCast, f.map_add, ih, f.map_one, ringNatCast]

lemma fpCast : ringNatCast (fpRing p hp) p = (fpRing p hp).zero :=
  (homCast (projection p hp) p).symm.trans (Fin.ext ((padCast p hp p 0).trans (by simp [fpRing])))

lemma primeOf (h : Nat.Prime p) : IsPrime p :=
  ⟨h.two_le, fun _ _ => h.dvd_mul.mp⟩

end OMA.Aux_mo_334371

section
open OMA.S_mo_334371 OMA.Aux_mo_334371

theorem OMA.solution : type_of% @OMA.S_mo_334371.main := by
  refine ⟨⟨primeOf 2 (by decide), primeOf 3 (by decide), primeOf 5 (by decide)⟩, fun p hp => ?_⟩
  have hp2 := hp.1
  have hk : HasNonzeroModPSquare (dgaKillP p) p := by
    refine ⟨(1 : Int), (Int.mul_one _).trans (killUnit p p).symm, fun ⟨z, hz⟩ => ?_⟩
    have := Int.le_of_dvd one_pos (⟨z, hz.symm⟩ : (p : Int) ∣ 1)
    omega
  have hf : ¬ HasNonzeroModPSquare (dgaFormal p hp2) p := fun ⟨x, _, hn⟩ =>
    hn ⟨(dgaFormal p hp2).zero 3, by rw [← formalOne p hp2 x, DGA.mul_zero_left, DGA.diff_zero]⟩
  refine ⟨fun x _ => ⟨(dgaFormal p hp2).zero 2, formalOne p hp2 x⟩,
    fun x hx => ⟨(0 : Int), (oddKill p 0 x hx hp2).symm⟩,
    fun k a => ⟨by cases k <;> first | trivial | exact if_neg (by simp [Nat.add_mod]),
      exists_congr fun z => by simp [dgaKillP, killPDiff, Nat.add_mod, eq_comm]⟩,
    fun k a h => oddKill p k a h hp2, zig p, hk, hf, fun h => hf ((zig p _ _ h).mpr hk), fun f => ?_,
    ⟨(p : Int)^(p-1), (mul_pow_sub_one (by omega : p ≠ 0) (p : Int)).trans (by rw [killUnit, Nat.cast_pow]),
      ⟨_, Int.mul_ediv_cancel' (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)⟩⟩,
    padNonzero p hp2, ⟨projection p hp2, fun y => ⟨ringNatCast (padicRing p hp2) y.val,
      Fin.ext ((padCast p hp2 y.val 0).trans (by simp [Nat.mod_eq_of_lt y.isLt]))⟩⟩, fun f => ?_⟩
  · have e : (0 : Int) = p :=
      (f.map_zero 0).symm.trans ((fpUnit p hp2 ▸ mapUnit f p).trans (killUnit p p))
    omega
  · apply padNonzero p hp2 1
    rw [pow_one, ← homCast f, fpCast, f.map_zero]

end
