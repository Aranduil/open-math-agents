import FormalConjectures.Paper.BollobasEldridgeCatlinConjecture
import Mathlib

-- Adapted for Lean 4.33.1 from Kang and Kim, A proof of the Bollobás–Eldridge–Catlin conjecture,
-- https://github.com/dykang-math/BEC-lean at dad6e58be786a6c9758a7e1131cab6e5b8774abd,
-- bounded-degree proof of Kim and Liu, arXiv:2612.10346, Theorem 1.3.
-- Port changes: combine dependencies, remove unused results, shorten identifiers,
-- expand order predicates, adapt conditional rewrites and degree instance conversions.
/-! Bounded-degree graph packing. The final specialization is at the end. -/
noncomputable section
/-
Adapted from https://github.com/math-xmum/Brouwer/blob/0733484a2d5abc562d22dadd403e8a9006730448/Gametheory/Scarf.lean
Changes for Lean 4.36: selective imports, namespace, explicit parameters and
order notation, and compatibility with strict project checks.

MIT License

Copyright (c) 2025 Math_XMUM

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the Software), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED AS IS, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
/-
Derived from Google DeepMind Formal Papers, PaperLib, HajnalSzemeredi.lean
https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/SimpleGraph/HajnalSzemeredi.lean
Licensed under the Apache License, Version 2.0, see LICENSE-Apache-2.0.txt.
Changes: separate namespace, expose the proof steps for the local audit, use
finite fibers directly and prove the one-color case without EquitableColoring.
-/
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the License);
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an AS IS BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Based on FormalConjectures/Paper/BollobasEldridgeCatlinConjecture.lean
https://github.com/google-deepmind/formal-conjectures/tree/ea085ee0475d03a3d69f2dd007a0fb1fcb1ce60a
Changes: two vertex types, partial packings, and finite cardinality lemmas.
-/
/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Wentao Li.

Licensed under the Apache License, Version 2.0 (the License);
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an AS IS BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
Adapted from Wentao Li, FCPalomar/SauerSpencer/Solution.lean
https://github.com/VictorLiwentao/fc-palomar-proofs/tree/b452164b17ccd6ed00110e9610a3cc023611d326
Changes: selective imports, project packing predicate, and arbitrary equinumerous types.
-/
namespace Ks
end Ks
namespace Kp
end Kp
open scoped Classical
open Ks Kp


-- Finite random experiments and moment bounds.
namespace Ks.gI
section
variable {X Y:Type*} [Fintype X] [Fintype Y]
end
variable {J:Type*} {P V:J→ Type*}
variable [∀a,Fintype (P a)] [∀a,Fintype (V a)]
end Ks.gI
namespace Ks
open MeasureTheory ProbabilityTheory
variable {Ω ι:Type*}
variable [MeasurableSpace Ω] {E:ι→ Set Ω} {μ:Measure Ω}
section
variable [IsFiniteMeasure μ]
end
lemma pH {A B:Set Ω} (hA:MeasurableSet A) (μ:Measure Ω):
  (cond μ A).real B=μ.real (B∩A)/μ.real A:=by
 simp only [Measure.real,cond_apply hA,ENNReal.toReal_mul,ENNReal.toReal_inv,
  Set.inter_comm A B,div_eq_mul_inv,mul_comm]
end Ks
namespace Ks.gI
open MeasureTheory ProbabilityTheory
abbrev law (Ω:Type*):@Measure Ω ⊤:=@uniformOn Ω ⊤ Set.univ
lemma vh {Ω:Type*} [Fintype Ω] (s:Set Ω):
  (law Ω).real s=(Fintype.card s:ℝ)/Fintype.card Ω:=by
 let:MeasurableSpace Ω:=⊤
 have:MeasurableSingletonClass Ω:=⟨fun _=> trivial⟩
 have hc:(Measure.count:Measure Ω) s=Fintype.card s:=by
  simpa using Measure.count_apply_finset s.toFinset
 rw [Measure.real,uniformOn_univ,hc,ENNReal.toReal_div,ENNReal.toReal_natCast,
  ENNReal.toReal_natCast]
lemma nH {Ω:Type*} [Fintype Ω] (s:Finset Ω):
  (law Ω).real (s:Set Ω)=(s.card:ℝ)/Fintype.card Ω:=by
 rw [vh]
 simp
variable {J:Type*} {P V:J→ Type*}
variable [∀a,Fintype (P a)] [∀a,Fintype (V a)]
variable {L:∀ a,P a→ Finset (V a)}
end Ks.gI
namespace Ks.aF
variable {P V:Type*} [Fintype P] [Fintype V]
variable {S T:Finset P} {τ ρ σ:P≃ V}
def eW (S:Finset P) (τ:P≃ V):Finset (P≃ V):=
 Finset.univ.filter fun σ=>∀ x∈ S,σ x=τ x
lemma vJ:
  σ∈ eW S τ↔∀ x∈ S,σ x=τ x:=by
 simp [eW]
lemma w0 (S:Finset P) (τ:P≃ V):τ∈ eW S τ:=
 vJ.mpr fun _ _=> rfl
lemma n3 (S:Finset P) (τ:P≃ V):
  (eW S τ).Nonempty:=
 ⟨τ,w0 S τ⟩
end Ks.aF
namespace Ks.aF
variable {P V I:Type*} {h m k:ℕ} {ν:ℝ}
variable {D:I→ Finset P} {f:I→(P≃ V)→ℝ}
def total [Fintype I] (f:I→(P≃ V)→ℝ) (σ:P≃ V):ℝ:=
 ∑ i,f i σ
variable [Fintype P] [Fintype V]
end Ks.aF
namespace Ks.aF
open MeasureTheory gI
variable {Ω:Type*}
def gU (C:Finset Ω):@Measure Ω ⊤:=
 @ProbabilityTheory.cond Ω ⊤ (law Ω) C
variable [Fintype Ω] {C:Finset Ω}
lemma qH (hc:C.Nonempty) (B:Set Ω):
  (gU C).real B=((C.filter fun x=> x∈ B).card:ℝ)/C.card:=by
 let:MeasurableSpace Ω:=⊤
 have:Nonempty Ω:=hc.to_set.nonempty
 have he:B∩(C:Set Ω)=(C.filter fun x=> x∈ B:Finset Ω):=by
  ext x
  simp [and_comm]
 rw [gU,pH (by trivial:MeasurableSet (C:Set Ω)),he,
  nH,nH,div_div_div_cancel_right₀
   (show (Fintype.card Ω:ℝ)≠0 from (Nat.cast_pos.mpr Fintype.card_pos).ne')]
lemma qI (hc:C.Nonempty) (x:Ω):
  (gU C).real {x}=if x∈ C then 1/(C.card:ℝ) else 0:=by
 rw [qH hc]
 have hf:(C.filter fun y=> y∈({x}:Set Ω))=if x∈ C then {x} else ∅:=by
  ext y
  by_cases hx:x∈ C
  ·simp [hx,and_iff_right_of_imp (show y=x→ y∈ C from fun he=> he.symm ▸ hx)]
  ·simp [hx]
   rintro hy rfl
   exact hx hy
 convert congrArg (fun t:Finset Ω=>(t.card:ℝ)/C.card) hf using 1
 ·congr 3
 ·split<;> simp
def gn (C:Finset Ω) (X:Ω→ℝ):ℝ:=
 ∑ σ,X σ*(gU C).real {σ}
lemma nL (hc:C.Nonempty) (X:Ω→ℝ):
  gn C X=(∑σ∈ C,X σ)/C.card:=by
 unfold gn
 rw [div_eq_mul_inv,Finset.sum_mul]
 calc
  _=∑ σ,if σ∈ C then X σ*(C.card:ℝ)⁻¹ else 0:=by
   apply Finset.sum_congr rfl
   intro σ _
   rw [qI hc]
   split<;> simp
  _=_:=by rw [← Finset.sum_filter]; simp
lemma vF (hc:C.Nonempty) {X:Ω→ℝ} {ν:ℝ}:
  gn C X≤ν↔(∑σ∈ C,X σ)≤ν*C.card:=by
 rw [nL hc,div_le_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hc))]
lemma vG (hc:C.Nonempty) {X:Ω→ℝ} (hx:∀ σ,0≤ X σ):
  0≤ gn C X:=by
 rw [nL hc]
 exact div_nonneg (Finset.sum_nonneg fun σ _=> hx σ) (by positivity)
end Ks.aF
namespace Ks.aF
variable {P V I:Type*} {h m k:ℕ} {ν:ℝ}
variable {D:I→ Finset P} {f:I→(P≃ V)→ℝ}
variable [Fintype P] [Fintype V] {X:(P≃ V)→ℝ}
def gK (m:ℕ) (X:(P≃ V)→ℝ) (ν:ℝ):Prop:=
 ∀ (S:Finset P) (τ:P≃ V),S.card≤ m→ gn (eW S τ) X≤ν
lemma gK.sum_le (hb:gK m X ν) (S:Finset P) (τ:P≃ V)
  (hs:S.card≤ m):
  ∑ σ∈ eW S τ,X σ≤ν*(eW S τ).card:=
 (vF (n3 S τ)).mp (hb S τ hs)
lemma gK.nonneg (hb:gK m X ν) (hx:∀ σ,0≤ X σ) (τ:P≃ V):
  0≤ν:=
 (vG (n3 ∅ τ) hx).trans (hb ∅ τ (by simp))
variable [Fintype I]
end Ks.aF
namespace Ks.aF
open MeasureTheory
variable {P V:Type*}
variable [Fintype P] [Fintype V] {S:Finset P} {τ σ ρ:P≃ V} {p:P} {v:V}
section
variable {Ω:Type*} [Fintype Ω] {A B:Finset Ω} {g:Ω→Ω} {r:ℕ}
end
end Ks.aF
namespace Ks.aF
open MeasureTheory
variable {P V:Type*} [Fintype P] [Fintype V] (S:Finset P) (τ:P≃ V)
abbrev db (S:Finset P):={p:P//p∉S}
abbrev oD (S:Finset P) (τ:P≃ V):=db S≃ db (S.image τ)
def eo (e:oD S τ):P≃ V:=
 let fixed:↥S≃↥(S.image τ):=τ.subtypeEquiv fun p=> by
  simp [Finset.mem_image,τ.injective.eq_iff]
 ((Equiv.sumCompl (fun p=> p∈ S)).symm.trans (Equiv.sumCongr fixed e)).trans
  (Equiv.sumCompl (fun v=> v∈ S.image τ))
end Ks.aF
namespace Ks.aF
open MeasureTheory
variable {Ω A B:Type*} [Fintype Ω] {C:Finset Ω} {X Y:Ω→ℝ}
def ax (P:Prop):ℝ:=if P then 1 else 0
end Ks.aF
namespace Ks.aF
open MeasureTheory
variable {P V:Type*} [Fintype P] [Fintype V] {S:Finset P} {τ:P≃ V}
 {p r:P} {u v:V}
end Ks.aF
namespace Ks.aF
variable {η ν:ℝ}
end Ks.aF
namespace Ks.aF
section
variable {Ω:Type*} {X:Ω→ℝ} {t:ℝ}
end
variable {P V I:Type*} {h m k:ℕ} {ν:ℝ}
variable {D:I→ Finset P} {f:I→(P≃ V)→ℝ}
variable [Fintype P] [Fintype V] [Fintype I] {η:ℝ}
end Ks.aF
namespace Ks.aF
open MeasureTheory
lemma fS (Q:Prop):0≤ ax Q:=by
 unfold ax
 split<;> simp
lemma jh (Q:Prop):ax Q≤1:=by
 unfold ax
 split<;> simp
variable {P V:Type*} {a:P→ℝ} {Z:Finset V}
variable [Fintype P] [Fintype V]
end Ks.aF
namespace Ks.am
structure Law (Ω:Type*) [Fintype Ω] where
 aU:Ω→ℝ
 nonneg:∀ ω,0≤ aU ω
 total:∑ ω,aU ω=1
open Ks.aF
variable {Ω V I:Type*} [Fintype Ω] {p:Law Ω} {E F:Ω→ Prop} {f g:Ω→ℝ}
def Law.avg (p:Law Ω) (f:Ω→ℝ):=∑ ω,f ω*p.aU ω
def Law.az (p:Law Ω) (E:Ω→ Prop):=p.avg (fun ω=> ax (E ω))
def Law.cond (p:Law Ω) (E F:Ω→ Prop):=p.az (fun ω=> E ω∧F ω)/p.az F
lemma Law.bQ (p:Law Ω) (a:ℝ):p.avg (fun _=> a)=a:=by
 rw [avg,← Finset.mul_sum,p.total,mul_one]
lemma Law.b9 (p:Law Ω) (h:∀ ω,0< p.aU ω→ f ω≤ g ω):
  p.avg f≤ p.avg g:=by
 refine Finset.sum_le_sum fun ω _=>?_
 rcases (p.nonneg ω).eq_or_lt with hh|hh
 ·simp [← hh]
 exact mul_le_mul_of_nonneg_right (h ω hh) hh.le
lemma Law.oW (p:Law Ω) (f g:Ω→ℝ):
  p.avg (fun ω=> f ω+g ω)=p.avg f+p.avg g:=by
 simp only [avg,add_mul,Finset.sum_add_distrib]
lemma Law.el (p:Law Ω) (a:ℝ) (f:Ω→ℝ):
  p.avg (fun ω=> a*f ω)=a*p.avg f:=by
 simp only [avg,mul_assoc,Finset.mul_sum]
lemma Law.dT (p:Law Ω) (S:Finset I) (f:I→Ω→ℝ):
  p.avg (fun ω=>∑ i∈ S,f i ω)=∑ i∈ S,p.avg (f i):=by
 simp only [avg,Finset.sum_mul]
 rw [Finset.sum_comm]
lemma Law.kz (p:Law Ω) (E:Ω→ Prop):
  p.az E=∑ ω with E ω,p.aU ω:=by
 simp only [az,avg,ax,Finset.sum_filter,ite_mul,one_mul,zero_mul]
lemma Law.wH (p:Law Ω) (E:Ω→ Prop):0≤ p.az E:=by
 rw [kz]
 exact Finset.sum_nonneg (fun ω _=> p.nonneg ω)
lemma Law.n6 (p:Law Ω) (h:∀ ω,0< p.aU ω→ E ω→ F ω):
  p.az E≤ p.az F:=by
 apply p.b9
 intro ω hw
 by_cases he:E ω
 ·simp [ax,he,h ω hw he]
 simpa [ax,he] using fS (F ω)
lemma Law.wJ (p:Law Ω) (E F:Ω→ Prop):
  p.az (fun ω=> E ω∨F ω)≤ p.az E+p.az F:=by
 rw [az,az,az,← oW]
 apply p.b9
 intro ω _
 by_cases he:E ω<;> by_cases hf:F ω<;> simp [ax,he,hf]
lemma Law.wG (p:Law Ω) (S:Finset I) (E:I→Ω→ Prop):
  p.az (fun ω=>∃ i∈ S,E i ω)≤∑ i∈ S,p.az (E i):=by
 simp only [az]
 rw [← p.dT S (fun i ω=> ax (E i ω))]
 apply p.b9
 intro ω _
 by_cases he:∃ i∈ S,E i ω
 ·obtain ⟨i,hi,hf⟩:=he
  apply (jh _).trans
  exact (show (1:ℝ)=ax (E i ω) by simp [ax,hf]).trans_le
   (Finset.single_le_sum (f:=fun j=> ax (E j ω)) (fun _ _=> fS _) hi)
 rw [show ax (∃i∈ S,E i ω)=0 by simp [ax,he]]
 exact Finset.sum_nonneg (fun _ _=> fS _)
lemma Law.vC (p:Law Ω) {a:ℝ} (hf:∀ ω,0≤ f ω)
  (he:∀ ω,E ω→ a≤ f ω):a*p.az E≤ p.avg f:=by
 rw [az,← el]
 apply p.b9
 intro ω _
 by_cases hh:E ω
 ·simpa [ax,hh] using he ω hh
 simpa [ax,hh] using hf ω
end Ks.am
namespace Ks.am
open Ks.aF
variable {Ω V I:Type*} [Fintype Ω] {p:Law Ω} {E F:Ω→ Prop} {f g:Ω→ℝ}
lemma Law.vH (p:Law Ω) (E F:Ω→ Prop):
  p.az (fun ω=> E ω∧F ω)≤ p.az F:=
 p.n6 (fun _ _ hh=> hh.2)
lemma Law.vb {a:ℝ}:
  p.az (fun ω=> E ω∧F ω)≤ a*p.az F↔
   (0< p.az F→ p.cond E F≤ a):=by
 rcases (p.wH F).eq_or_lt with he|he
 ·have ht:=p.vH E F
  rw [← he,mul_zero]
  simpa [← he] using ht
 rw [imp_iff_right he,cond,div_le_iff₀ he]
open MeasureTheory
variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
 (μ:Measure Ω) [IsProbabilityMeasure μ]
end Ks.am
namespace Ks.am
open Ks.aF
variable {Ω V I:Type*} [Fintype Ω] {p:Law Ω} {E F:Ω→ Prop} {f g:Ω→ℝ}
lemma Law.e9 [Fintype I] (p:Law Ω) (obs:Ω→ I)
  (hf:∀ ω,0≤ f ω) (hc:∀ ω ω',obs ω=obs ω'→ f ω=f ω')
  {b:ℝ} (he:∀ i,p.az (fun ω=> E ω∧obs ω=i)≤ b*p.az (fun ω=> obs ω=i)):
  p.avg (fun ω=> f ω*ax (E ω))≤ b*p.avg f:=by
 unfold avg
 rw [← Finset.sum_fiberwise Finset.univ obs,← Finset.sum_fiberwise Finset.univ obs
  (fun ω=> f ω*p.aU ω),Finset.mul_sum]
 apply Finset.sum_le_sum
 intro i _
 let S:=Finset.univ.filter fun ω=> obs ω=i
 rcases S.eq_empty_or_nonempty with hs|⟨x,hx⟩
 ·simp only [S] at hs
  rw [hs,Finset.sum_empty,Finset.sum_empty,mul_zero]
 have hh (ω) (hw:ω∈ S):f ω=f x:=
  hc ω x ((Finset.mem_filter.mp hw).2.trans (Finset.mem_filter.mp hx).2.symm)
 have hl:(∑ω∈ S,f ω*ax (E ω)*p.aU ω)=
   f x*p.az (fun ω=> E ω∧obs ω=i):=by
  have ht:p.az (fun ω=> E ω∧obs ω=i)=∑ ω∈ S,if E ω then p.aU ω else 0:=by
   rw [kz,← Finset.sum_filter]
   apply Finset.sum_congr _ (fun _ _=> rfl)
   ext; simp [S,and_comm]
  rw [ht,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω hw
  by_cases ha:E ω<;> simp [ax,ha,hh ω hw]
 have hr:(∑ω∈ S,f ω*p.aU ω)=f x*p.az (fun ω=> obs ω=i):=by
  rw [kz,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun ω hw=> by rw [hh ω hw])
 rw [hl,hr,mul_left_comm b]
 exact mul_le_mul_of_nonneg_left (he i) (hf x)
end Ks.am
namespace Ks.am
open Ks.aF
variable {Ω V I:Type*} [Fintype Ω] {p:Law Ω} {E F:Ω→ Prop} {f g:Ω→ℝ}
 {m:ℕ} {d:Ω→ Fin m→ V} {S Z:Finset V} {P:ℝ}
def gE (i:Fin m) (x y:Fin m→ V):=∀ j:Fin m,j< i→ x j=y j
def iH (i:Fin m):ℕ:=m-i.val
def fQ (p:Law Ω) (d:Ω→ Fin m→ V) (b:ℕ→ℝ):=
 ∀ (i:Fin m),3≤ iH i→∀ (y:Fin m→ V),
  0< p.az (fun ω=> gE i (d ω) y)→
  ∀ x,p.cond (fun ω=> d ω i=x) (fun ω=> gE i (d ω) y)≤ b (iH i)
lemma ol {b:ℕ→ℝ}:
  fQ p d b↔∀ i:Fin m,3≤ iH i→∀ (y:Fin m→ V) x,
   p.az (fun ω=> d ω i=x∧gE i (d ω) y)≤
    b (iH i)*p.az (fun ω=> gE i (d ω) y):=by
 simp only [Law.vb,fQ]
 exact ⟨fun h i hi y x hy=> h i hi y hy x,fun h i hi y hy x=> h i hi y x hy⟩
end Ks.am
namespace Ks.am
open Ks.aF
variable {Ω V I:Type*} [Fintype Ω] [Fintype I] {p:Law Ω} {E F:Ω→ Prop} {f g:Ω→ℝ}
lemma Law.i1 (p:Law Ω) (hf:∀ x,0< p.aU x→0≤ f x):
  0≤ p.avg f:=(p.bQ 0).symm.le.trans (p.b9 hf)
lemma Law.dS (p:Law Ω) (h:∀ x,0< p.aU x→ f x=g x):
  p.avg f=p.avg g:=
 le_antisymm (p.b9 (fun i hi=>(h i hi).le)) (p.b9 (fun i hi=>(h i hi).ge))
lemma Law.oY (p:Law Ω) (f g:Ω→ℝ):
  p.avg (fun i=> f i - g i)=p.avg f - p.avg g:=by
 simp only [avg,sub_mul,Finset.sum_sub_distrib]
lemma Law.wI (p:Law Ω) (h:∀ i,0< p.aU i→¬E i):p.az E=0:=
 (p.dS (g:=fun _=>0) (fun i hi=> by simp [ax,h i hi])).trans (p.bQ 0)
def Law.point (x:Ω):Law Ω where
 aU y:=if y=x then 1 else 0
 nonneg y:=by split<;> simp
 total:=by simp
def Law.mix (p:Law I) (q:I→ Law Ω):Law Ω where
 aU x:=p.avg (fun i=>(q i).aU x)
 nonneg x:=p.i1 (fun i _=>(q i).nonneg x)
 total:=by
  rw [← p.dT Finset.univ (fun x i=>(q i).aU x)]
  simp only [Law.total,p.bQ]
lemma Law.vQ (p:Law I) (q:I→ Law Ω) (f:Ω→ℝ):
  (p.mix q).avg f=p.avg (fun i=>(q i).avg f):=by
 change∑x,f x*p.avg (fun i=>(q i).aU x)=_
 simp only [← p.el]
 exact (p.dT Finset.univ (fun x i=> f x*(q i).aU x)).symm
lemma Law.nQ (p:Law I) (q:I→ Law Ω) (E:Ω→ Prop):
  (p.mix q).az E=p.avg (fun i=>(q i).az E):=p.vQ q _
lemma Law.vR {p:Law I} {q:I→ Law Ω} {x:Ω}
  (hx:0<(p.mix q).aU x):∃ i,0< p.aU i∧0<(q i).aU x:=by
 by_contra! he
 have hh:(p.mix q).aU x≤ p.avg (fun _=>0):=p.b9 he
 exact hx.not_ge (hh.trans_eq (p.bQ 0))
def Law.push (p:Law I) (f:I→Ω):Law Ω:=p.mix (fun i=> Law.point (f i))
end Ks.am
namespace Ks.am
open aF
variable {Ω V I U J:Type*} [Fintype Ω] [Fintype V] [Fintype U]
 [Nonempty U] {X S T:Finset V} {x y:V} {A:Finset I} {K:Finset J}
 {a b:ℝ} {m d k:ℕ}
def av (Ω:Type*) [Fintype Ω] [Nonempty Ω]:Law Ω where
 aU _:=(Fintype.card Ω:ℝ)⁻¹
 nonneg _:=by positivity
 total:=by
  simp
lemma fd (f:U→ℝ):
  (av U).avg f=(∑u,f u)/Fintype.card U:=by
 simp only [Law.avg,av,← Finset.sum_mul,div_eq_mul_inv]
lemma je (e:Equiv.Perm U) (f:U→ℝ):
  (av U).avg (fun x=> f (e x))=(av U).avg f:=by
 rw [fd,fd,Equiv.sum_comp e f]
lemma gS [Nonempty Ω] (f:U×Ω→ℝ):
  (av (U×Ω)).avg f=(av U).avg (fun x=>(av Ω).avg (fun y=> f (x,y))):=by
 simp only [fd,Fintype.card_prod,Fintype.sum_prod_type,div_eq_mul_inv,← Finset.sum_mul,Nat.cast_mul,mul_inv]
 ring
def om (S:Finset V):Equiv.Perm ((V→ U)×(V→ U)):=
 let e:=fun p:(V→ U)×(V→ U)=>
  ((fun i=> if i∈ S then p.2 i else p.1 i),fun i=> if i∈ S then p.1 i else p.2 i)
 have h:Function.Involutive e:=by
  intro p
  ext i<;> by_cases hi:i∈ S<;> simp [e,hi]
 ⟨e,e,h,h⟩
def cT (S:Finset V) (f:(V→ U)→ℝ):Prop:=
 ∀ σ τ,(∀i∈ S,σ i=τ i)→ f σ=f τ
lemma cT.independent {f g:(V→ U)→ℝ} (hf:cT S f)
  (hg:cT T g) (hd:Disjoint S T):
  (av _).avg (fun σ=> f σ*g σ)=(av _).avg f*(av _).avg g:=by
 let F (p:(V→ U)×(V→ U)):=f p.2*g p.1
 have he:(fun p=> F (om S p))=fun p=> f p.1*g p.1:=by
  funext p
  exact congrArg₂ (·*·) (hf _ _ (fun i hi=> if_pos hi))
   (hg _ _ (fun i hi=> if_neg (Finset.disjoint_right.mp hd hi)))
 have hh:=je (om S) F
 rw [he,gS,gS] at hh
 simp only [Law.bQ,F] at hh
 rw [hh,← Law.el]
 refine (av _).dS fun σ _=>?_
 rw [mul_comm,← Law.el]
 exact (av _).dS fun τ _=> mul_comm _ _
lemma lu (x:V) (f:(V→ U)→ℝ):
  (av _).avg f=(av _).avg fun σ=>(av _).avg fun u=> f (Function.update σ x u):=by
 let sw:=fun p:(V→ U)×U=>(Function.update p.1 x p.2,p.1 x)
 have h:Function.Involutive sw:=by
  intro p
  simp [sw]
 let e:Equiv.Perm ((V→ U)×U):=⟨sw,sw,h,h⟩
 have he:=(je e (fun p=> f p.1)).symm
 rw [gS,gS] at he
 simp only [Law.bQ] at he
 exact he
lemma ls (x:V) (f:U→ℝ):
  (av (V→ U)).avg (fun σ=> f (σ x))=(av U).avg f:=by
 rw [lu x]
 simp [Law.bQ]
lemma qb (U:Type*) [Fintype U] [Nonempty U] (hne:x≠y):
  (av (V→ U)).az (fun σ=>σ x=σ y)=1/(Fintype.card U:ℝ):=by
 rw [Law.az,lu x]
 simp_rw [Function.update_self,Function.update_of_ne hne.symm]
 apply Eq.trans _ ((av (V→ U)).bQ _)
 refine (av _).dS fun σ _=>?_
 simp [fd,ax]
end Ks.am
namespace Ks.am
open aF
variable {Ω V I U J:Type*} [Fintype Ω] [Fintype V] [Fintype U]
 [Nonempty U] {X S T:Finset V} {x y:V} {A:Finset I} {K:Finset J}
 {a b:ℝ} {m d k:ℕ}
variable {D:I→ Finset V} {B:I→ Finset I}
 {f:I→(V→ U)→ℝ}
def cx (f:U→ℝ) (x:U):=f x - (av U).avg f
lemma ps (f:U→ℝ):(av U).avg (cx f)=0:=by
 unfold cx
 rw [Law.oY,Law.bQ,sub_self]
lemma cT.aV {g:(V→ U)→ℝ} (h:cT X g):cT X (cx g):=
 fun σ τ he=> congrArg (·- (av _).avg g) (h σ τ he)
lemma ld {f:U→ℝ} (h:∀ x,f x∈ Set.Icc (0:ℝ) 1) (x:U):
  |cx f x|≤1:=by
 have hn:=(av _).i1 (f:=f) (fun i _=>(h i).1)
 have hu:=((av _).b9 (f:=f) (g:=fun _=>1)
  (fun i _=>(h i).2)).trans_eq ((av _).bQ 1)
 obtain ⟨hx,hx'⟩:=h x
 rw [cx,abs_le]
 constructor<;> linarith
lemma vt (hb:∀ i∈ A,(B i).card≤ d)
  (hd:∀ i∈ A,∀ j∈ A,j∉B i→ Disjoint (D i) (D j))
  (hf:∀ i∈ A,cT (D i) (f i))
  (hu:∀ i∈ A,∀ σ,f i σ∈ Set.Icc (0:ℝ) 1):
  (av _).avg (fun σ=>(∑i∈ A,cx (f i) σ)^2)≤(A.card:ℝ)*d:=by
 have row (i) (hi:i∈ A):
   ∑ j∈ A,(av _).avg (fun σ=> cx (f i) σ*cx (f j) σ)≤ d:=by
  have h (j) (hj:j∈ A):
    (av _).avg (fun σ=> cx (f i) σ*cx (f j) σ)≤
     if j∈ B i then 1 else 0:=by
   split
   ·refine ((av _).b9 (g:=fun _=>1) (fun σ _=>?_)).trans_eq
     ((av _).bQ _)
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul (ld (hu i hi) _) (ld (hu j hj) _)
     (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
   rename_i he
   rw [(hf i hi).aV.independent (hf j hj).aV (hd _ hi _ hj he),ps,
    zero_mul]
  apply (Finset.sum_le_sum h).trans
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr ((Finset.card_le_card
   (show (A.filter fun j=> j∈ B i)⊆B i from fun _ hj=>(Finset.mem_filter.mp hj).2)).trans
   (hb _ hi))
 simp_rw [sq,Finset.sum_mul,Finset.mul_sum,Law.dT]
 exact (Finset.sum_le_sum row).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])
lemma nJ (U:Type*) [Fintype U] [Nonempty U] (K:Finset J)
  (f:J→ I→(V→ U)→ℝ) (hb:∀ i∈ A,(B i).card≤ d)
  (hd:∀ i∈ A,∀ j∈ A,j∉B i→ Disjoint (D i) (D j))
  (hf:∀ t∈ K,∀ i∈ A,cT (D i) (f t i))
  (hu:∀ t∈ K,∀ i∈ A,∀ σ,f t i σ∈ Set.Icc (0:ℝ) 1)
  (ha:0≤ a) (hk:(K.card:ℝ)*((A.card:ℝ)*d)≤ a^2):
  ∃ σ,∀ t∈ K,|(∑i∈ A,f t i σ) - (∑i∈ A,(av _).avg (f t i))|≤ a:=by
 let cost (σ):=∑ t∈ K,(∑i∈ A,cx (f t i) σ)^2
 obtain ⟨σ,_,hσ⟩:=Finset.exists_min_image _ cost (Finset.univ_nonempty)
 have he:cost σ≤(av _).avg cost:=((av _).bQ (cost σ)).symm.le.trans
  ((av _).b9 fun τ _=> hσ τ (Finset.mem_univ _))
 have hh:(av _).avg cost≤ a^2:=by
  unfold cost
  rw [Law.dT]
  exact (Finset.sum_le_sum (fun t ht=> vt hb hd (hf t ht) (hu t ht))).trans
   (by rw [Finset.sum_const,nsmul_eq_mul]; exact hk)
 refine ⟨σ,fun t ht=>?_⟩
 have hc:=(Finset.single_le_sum (f:=fun t=>(∑i∈ A,cx (f t i) σ)^2)
  (fun _ _=> sq_nonneg _) ht).trans (he.trans hh)
 rw [← Finset.sum_sub_distrib]
 exact (sq_le_sq.mp hc).trans_eq (abs_of_nonneg ha)
end Ks.am
namespace Ks.am
open aF
variable {Ω V I U J:Type*} [Fintype Ω] [Fintype V] [Fintype U]
 [Nonempty U] {X S T:Finset V} {x y:V} {A:Finset I} {K:Finset J}
 {a b:ℝ} {m d k:ℕ}
omit [Fintype V] in
lemma ep (S:Finset V) (P:V→ Prop) [DecidablePred P]:
  ∑ x∈ S,ax (P x)=((S.filter P).card:ℝ):=by
 rw [Finset.card_filter,Nat.cast_sum]
 refine Finset.sum_congr rfl fun x _=>?_
 by_cases h:P x<;> simp [ax,h]
def dC {V U:Type*} [LinearOrder U] (S:Finset V) (σ:V→ U) (x:V):=
 (S.filter fun y=>σ y<σ x).card
def dw (q m k:ℕ) (a:ℝ):=
 a≤1∧∀ j:ℕ,k≤ j*m→ q*a≤ j
omit [Fintype V] [Fintype U] [Nonempty U] in
lemma dw.sum_le [LinearOrder U] (h:dw S.card m k a) (σ:V→ U):
  S.card*a≤∑ x∈ S,ax (dC S σ x*m< k):=by
 let B:=S.filter fun x=> dC S σ x*m< k
 have he:(∑x∈ S,ax (dC S σ x*m< k))=(B.card:ℝ):=ep S _
 rw [he]
 rcases (S \ B).eq_empty_or_nonempty with hz|hn
 ·have h':S⊆B:=Finset.sdiff_eq_empty_iff_subset.mp hz
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) h.1).trans (by exact_mod_cast Finset.card_le_card h')
 obtain ⟨x,hx,hm⟩:=Finset.exists_min_image _ σ hn
 obtain ⟨hx,hb⟩:=Finset.mem_sdiff.mp hx
 apply (h.2 (dC S σ x) (le_of_not_gt fun he=> hb (Finset.mem_filter.mpr ⟨hx,he⟩))).trans
 apply Nat.cast_le.mpr
 refine Finset.card_le_card fun y hy=>?_
 obtain ⟨hy,hlt⟩:=Finset.mem_filter.mp hy
 exact Classical.byContradiction fun hn=> hlt.not_ge (hm y (Finset.mem_sdiff.mpr ⟨hy,hn⟩))
omit [Fintype V] [Fintype U] [Nonempty U] in
lemma p5 [LinearOrder U] (σ:V→ U) (hx:x∈ S) (hy:y∈ S):
  dC S ((Equiv.swap x y).arrowCongr (Equiv.refl U) σ) x=dC S σ y:=by
 have h (z) (hz:z∈ S):Equiv.swap x y z∈ S:=by
  rw [Equiv.swap_apply_def]
  split_ifs<;> assumption
 refine Finset.card_bij' (fun z _=> Equiv.swap x y z) (fun z _=> Equiv.swap x y z)
  ?_ ?_ (fun z _=> Equiv.swap_apply_self _ _ _) (fun z _=> Equiv.swap_apply_self _ _ _)
 ·intro z hz
  obtain ⟨hz,hle⟩:=Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨h z hz,by simpa [Equiv.arrowCongr_apply] using hle⟩
 intro z hz
 obtain ⟨hz,hle⟩:=Finset.mem_filter.mp hz
 exact Finset.mem_filter.mpr ⟨h z hz,by simpa [Equiv.arrowCongr_apply] using hle⟩
lemma dw.pu (U:Type*) [Fintype U] [Nonempty U] [LinearOrder U]
  (h:dw S.card m k a) (hx:x∈ S):
  a≤(av (V→ U)).az (fun σ=> dC S σ x*m< k):=by
 let p:=av (V→ U)
 let g (x:V) (σ:V→ U):=ax (dC S σ x*m< k)
 have he (y) (hy:y∈ S):p.avg (g y)=p.avg (g x):=by
  rw [← je ((Equiv.swap x y).arrowCongr (Equiv.refl U)) (g x)]
  exact p.dS fun σ _=> by simp [g,p5 _ hx hy]
 have hh:S.card*a≤ p.avg (fun σ=>∑ y∈ S,g y σ):=
  (p.bQ _).symm.le.trans (p.b9 (fun σ _=> h.sum_le σ))
 rw [p.dT S g,Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul] at hh
 exact le_of_mul_le_mul_left hh (by exact_mod_cast Finset.card_pos.mpr ⟨x,hx⟩)
end Ks.am

-- Scarf lemma for the balanced allocation argument.
namespace Ks.Scarf
universe u v
section fiberlemma
open Finset
variable {α:Type u} {β:Type v} [DecidableEq α] [DecidableEq β]
lemma ki (s:Finset α) (f:α→β) (h:s.card=(Finset.image f s).card+1):∃ a b,a∈ s∧b∈ s∧f a=f b∧a≠b∧Set.InjOn f (s \ ({a,b}:Finset α)):=by
 have of_card_domain_eq_card_image_succ  (s:Finset α) (f:α→β) (h:s.card=(Finset.image f s).card+1):
 ∃ a b,a∈ s∧b∈ s∧f a=f b∧a≠b:=by
  suffices ¬ Set.InjOn f s by
   contrapose! this
   tauto
  by_contra h1
  linarith [Finset.card_image_of_injOn h1]
 obtain ⟨a,b,as,bs,h1,h2⟩:=of_card_domain_eq_card_image_succ s f h
 have absub:{a,b}⊆s:=Finset.insert_subset as (Finset.singleton_subset_iff.mpr bs)
 use a,b
 repeat apply And.intro;assumption
 rw [←Finset.coe_sdiff]
 apply Finset.injOn_of_card_image_eq
 rw [Finset.card_sdiff_of_subset absub]
 ·have:(Finset.image f (s \ {a,b})).card=(Finset.image f s).card - 1:=by
   have aux1:∀ c,c∈ s→ c≠a→ c≠b→ f c≠f a:=by
    intro c cs ca cb fcfa
    have cardabc:({a,b,c}:Finset α).card=3:=by
     rw [Finset.card_eq_three]
     use a,b,c
     tauto
    have abcss:{a,b,c}⊆s:=by
     apply Finset.insert_subset as
     apply Finset.insert_subset bs (by simp [cs])
    have:(image f s).card< s.card - 1:=
     calc
      _=(image f ((s \ {a,b,c})∪{a,b,c})).card:=
       congrArg _ (congrArg _ (Eq.symm (sdiff_union_of_subset abcss)))
      _=(image f (s \ {a,b,c})∪image f {a,b,c}).card:=
       congrArg _ (Finset.image_union _ _)
      _≤(image f (s \ {a,b,c})).card+(image f {a,b,c}).card:=
       Finset.card_union_le _ _
      _=(image f (s \ {a,b,c})).card+1:=by
       simp [Finset.card_eq_one]
       exact ⟨f a,by simp [←h1,fcfa]⟩
      _≤(s \ {a,b,c}).card+1:=by
       simp [Finset.card_image_le]
      _=s.card - 3+1:=by
       rw [Finset.card_sdiff_of_subset abcss,cardabc]
      _<_:=by
       have:2< s.card:=by
        have:=Finset.card_le_card abcss
        omega
       omega
    omega
   have aux2:Finset.image f (s \ {a,b})=Finset.image f s \ {f a}:=by
    ext x
    constructor<;> intro h1'
    ·obtain ⟨c,csdiff,fcx⟩:=Finset.mem_image.1 h1'
     obtain ⟨cs,cneab⟩:=Finset.mem_sdiff.1 csdiff
     simp at cneab
     simp
     exact ⟨⟨c,cs,fcx⟩,by simp [← fcx]; exact aux1 c cs cneab.1 cneab.2⟩
    ·simp at h1'
     obtain ⟨c,cs,fcx⟩:=h1'.1
     simp [←fcx]
     use c
     simp [cs]
     by_contra! hf
     by_cases ceqa:c=a
     ·rw [ceqa] at fcx; rw [fcx] at h1'; tauto
     ·rw [hf ceqa,←h1] at fcx; rw [fcx] at h1; tauto
   rw [aux2,Finset.card_sdiff_of_subset (by
    simpa using Finset.singleton_subset_iff.mpr (Finset.mem_image.mpr ⟨a,as,rfl⟩)),
    card_singleton]
  rw [this,Finset.card_pair h2,h]
  simp
end fiberlemma
open Classical
open Finset
variable {T:Type*} [Inhabited T]
variable {I:Type*}
class e3 (I T:Type*) where
 IST:I→ LinearOrder T
instance:FunLike (e3 I T) I (LinearOrder T) where
 coe:=fun a=> a.IST
 coe_injective:=fun f g h=> by cases f; cases g; congr
variable [IST:e3 I T]
abbrev cN (i:I) (x y:T):=(IST i).lt x y
abbrev bg (i:I) (x y:T):=(IST i).le x y
namespace e3
variable (σ:Finset T) (C:Finset I) {τ:Finset T} {D:Finset I}
def bo:=
 ∀ y,∃ i∈ C,∀ x∈σ,bg i y x
variable {σ C} in
lemma k0 (h:IST.bo σ C):C.Nonempty:=by
 obtain ⟨j,hj⟩:=h default
 exact ⟨j,hj.1⟩
omit [Inhabited T] in
lemma fL (σ τ:Finset T) (C:Finset I):
 τ⊆σ→ bo σ C→ bo τ C:=by
  intro h1 h2 y
  obtain ⟨j,hj⟩:=h2 y
  use j,hj.1
  intro x hx
  exact hj.2 x (h1 hx)
omit [Inhabited T] in
lemma ox (σ:Finset T) (C D:Finset I):
 C⊆D→ bo σ C→ bo σ D:=by
  intro h1 h2 y
  obtain ⟨j,hj⟩:=h2 y
  use j,(h1 hj.1)
  intro x hx
  exact hj.2 x hx
abbrev ac {σ:Finset T} (h2:σ.Nonempty) (i:I):T:=@Finset.min' _ (IST i) _ h2
omit [Inhabited T] in
lemma fv {σ:Finset T} {C:Finset I} (h1:IST.bo σ C) (h2:σ.Nonempty):σ=C.image (ac h2):=
 by
  ext a
  constructor
  ·intro ha
   rw [mem_image]
   by_contra  hm
   push Not at hm
   obtain ⟨i,hi1,hi2⟩:=h1 a
   replace hm:=hm i hi1
   rw [ac] at hm
   have ha1:=@Finset.le_min' _ (IST i) _ h2 a hi2
   have ha2:=@Finset.min'_le _ (IST i) _ _ ha
   apply hm
   refine @eq_of_le_of_ge _ (IST i).toPartialOrder _ _ ha2 ha1
  ·suffices h:∀ x∈ C,ac h2 x=a→ a∈σ from
   by simp;exact h
   intro _ _ ha
   simp [ac,<-ha,Finset.min'_mem]
omit [Inhabited T] in
lemma pk {σ:Finset T} {C:Finset I} (h1:IST.bo σ C):σ.card≤ C.card:=by
 by_cases h2:σ.Nonempty
 ·rw [fv h1 h2]
  apply Finset.card_image_le
 ·rw [not_nonempty_iff_eq_empty] at h2
  simp only [h2,card_empty,zero_le]
abbrev cg:=bo σ C
abbrev ba:=cg σ C∧C.card=σ.card
lemma xy {σ:Finset T} {C:Finset I} (h:ba σ C):σ.Nonempty:=by
 have hC:C.Nonempty:=k0 h.1
 have yo:0< C.card:=Finset.card_pos.2 hC
 have dF:σ.card=C.card:=h.2.symm
 have bD:0<σ.card:=by rwa [dF]
 exact Finset.card_pos.1 bD
abbrev bK:=cg σ C∧C.card=σ.card+1
variable [DecidableEq T] [DecidableEq I]
inductive aX (τ:Finset T) (D:Finset I) (σ:Finset T) (C:Finset I):Prop
 | idoor (h0:cg σ C) (h1:bK τ D) (x:T) (h1:x∉τ) (h2:insert x τ=σ) (h3:D=C)
 | odoor (h0:cg σ C) (h1:bK τ D) (j:I) (h1:j∉C) (h2:τ=σ) (h3:D=insert j C)
variable {σ C} in
omit [Inhabited T] in
lemma ir (h1:aX τ D σ C):IST.ba σ C:=by
 cases h1
 ·rename_i h0 h2 x h3 h4 h5
  constructor
  ·exact h0
  ·simp only [<-h5,h2.2,<-h4,h3,not_false_eq_true,Finset.card_insert_of_notMem]
 ·rename_i h0 h2 x h3 h4 h5
  constructor
  ·exact h0
  ·have h6:=Finset.card_insert_of_notMem h3
   subst h4
   replace h5:D.card=(insert x C).card:=by rw [h5]
   rw [h6] at h5
   rw [h2.2] at h5
   exact Eq.symm $ (add_left_inj _).1 h5
variable (τ D) in
abbrev ct:=IST.bK τ D∧τ=Finset.empty
variable (τ D) in
abbrev iq:=IST.bK τ D∧τ.Nonempty
omit [Inhabited T] [DecidableEq T] [DecidableEq I] in
lemma we (i:I):IST.ct Finset.empty {i}:=by
 constructor
 ·rw [bK,cg,bo]
  constructor
  ·intro y; use i
   constructor
   ·exact Finset.mem_singleton.2 (rfl)
   ·intro x hx
    contradiction
  ·simp only [Finset.card_singleton]
   rfl
 ·rfl
omit [Inhabited T] [DecidableEq T] [DecidableEq I] in
lemma wd (h:IST.ct τ  D):τ=Finset.empty∧∃ i,D={i}:=by
 obtain ⟨h1,h2⟩:=h
 subst h2
 obtain ⟨_,h3⟩:=h1
 replace h4:D.card=1:=by
  simp_all
  rfl
 exact ⟨rfl,Finset.card_eq_one.1 h4⟩
section KeyLemma
def aw (τ:Finset T) (D:Finset I) (i:I) (aa:τ.Nonempty):Set T:=
 {y:T | ∀k∈ D,k≠i→ cN k (ac aa k) y}
def cG (τ:Finset T) (D:Finset I) (i:I) (aa:τ.Nonempty) (x:T):Prop:=
 x∈ aw τ D i aa∧∀ y∈ aw τ D i aa,bg i y x
def bx [Fintype T] (τ:Finset T) (D:Finset I) (i:I) (aa:τ.Nonempty)
  (h:(aw τ D i aa).Nonempty):T:=
 @Finset.max' _ (IST i) (aw τ D i aa).toFinset (Set.toFinset_nonempty.mpr h)
omit[Inhabited T][DecidableEq T][DecidableEq I] in
lemma eR [Fintype T] (τ:Finset T) (D:Finset I) (i:I) (aa:τ.Nonempty)
  (h:(aw τ D i aa).Nonempty):
  cG τ D i aa (bx τ D i aa h):=by
 unfold cG bx
 let s_finset:=(aw τ D i aa).toFinset
 have sB:s_finset.Nonempty:=Set.toFinset_nonempty.mpr h
 constructor
 ·rw [←Set.mem_toFinset]
  exact @Finset.max'_mem _ (IST i) s_finset sB
 ·intros y hy
  rw [←Set.mem_toFinset] at hy
  apply @Finset.le_max' _ (IST i)
  exact hy
omit [Inhabited T] in
lemma nB [Fintype T] (τ:Finset T) (D:Finset I)
  (an:IST.bK τ D) (aa:τ.Nonempty):
  ∀ i∈ D,(IST.bo τ (D.erase i)↔
   (∃a b,a∈ D∧b∈ D∧a≠b∧
    ac aa a=ac aa b∧
    (i=a∨i=b)∧
    aw τ D i aa=∅)):=by
 intro i hi
 constructor
 ·intro fh
  have dF:D.card=τ.card+1:=an.2
  have jx:D.card=(D.image (ac aa)).card+1:=by
   have eD:IST.bo τ D:=an.1
   have yy:D.image (ac aa)⊆τ:=by
    intro x hx
    simp at hx
    obtain ⟨j,_,tW⟩:=hx
    rw [←tW,ac]
    exact @Finset.min'_mem _ (IST j) τ aa
   have jy:D.image (ac aa)=τ:=by
    convert (fv eD aa).symm
   rw [dF,jy]
  obtain ⟨a,b,aG,aH,aI,dG,_⟩:=ki D (ac aa) jx
  use a,b,aG,aH,dG,aI
  by_cases js:i=a∨i=b
  ·constructor
   ·exact js
   ·ext y
    simp [aw]
    obtain ⟨k,m9,di⟩:=fh y
    have dj:k∈ D:=(Finset.mem_erase.mp m9).2
    have c3:k≠i:=(Finset.mem_erase.mp m9).1
    use k,dj,c3
  ·push Not at js
   obtain ⟨rQ,rR⟩:=js
   have rb:a∈ D.erase i:=Finset.mem_erase.mpr ⟨rQ.symm,aG⟩
   have rc:b∈ D.erase i:=Finset.mem_erase.mpr ⟨rR.symm,aH⟩
   have sC:¬Set.InjOn (ac aa) (D.erase i:Set I):=by
    intro dW
    exact dG (dW rb rc aI)
   have l5:((D.erase i).image (ac aa)).card<(D.erase i).card:=by
    by_contra mz
    push Not at mz
    have ap:((D.erase i).image (ac aa)).card=(D.erase i).card:=
     le_antisymm Finset.card_image_le mz
    have dW:Set.InjOn (ac aa) (D.erase i:Set I):=
     Finset.injOn_of_card_image_eq ap
    exact sC dW
   exfalso
   have rr:=fv fh aa
   have mD:τ.card=((D.erase i).image (ac aa)).card:=by
    congr; ext; simp [rr]
   have sO:τ.card=(D.erase i).card:=by
    rw [Finset.card_erase_of_mem hi,an.2]; simp
   rw [sO] at mD
   rw [mD] at l5
   exact not_lt.mpr (le_refl _) l5
 ·rintro ⟨a,b,aG,aH,dG,aI,yv,fV⟩
  intro y
  unfold aw at fV
  simp only [Set.mem_ofPred_eq,Set.eq_empty_iff_forall_notMem] at fV
  specialize fV y
  push Not at fV
  obtain ⟨k,c2,c3,t2⟩:=fV
  use k
  constructor
  ·exact Finset.mem_erase.mpr ⟨c3,c2⟩
  ·intro x hx
   let:LinearOrder T:=IST k
   have eL:bg k y (ac aa k):=t2
   have su:bg k (ac aa k) x:=Finset.min'_le τ x hx
   exact @le_trans _ (IST k).toPreorder _ _ _ eL su
omit [Inhabited T] [DecidableEq I] in
lemma nP (τ:Finset T) (aa:τ.Nonempty)
  (x:T) (i:I):
  ac (Finset.insert_nonempty x τ) i=ac aa i∨
   ac (Finset.insert_nonempty x τ) i=x:=by
 let:=IST i
 change (insert x τ).min' _=τ.min' aa∨(insert x τ).min' _=x
 have bC:(insert x τ).min' (Finset.insert_nonempty x τ)=
   min x (τ.min' aa):=by
  convert (@Finset.min'_insert T (IST i) x τ aa) using 1
  apply le_antisymm
  ·apply Finset.le_min'
   intro y hy
   apply Finset.min'_le
   simpa using hy
  ·apply Finset.le_min'
   intro y hy
   apply Finset.min'_le
   simpa using hy
 rw [bC]
 rcases le_total x (τ.min' aa) with h | h
 ·exact Or.inr (min_eq_left h)
 ·exact Or.inl (min_eq_right h)
omit [Inhabited T] in
lemma nC [Fintype T]
  (τ:Finset T) (D:Finset I) (x:T)
  (an:IST.bK τ D) (aa:τ.Nonempty) (mA:x∉τ)
  (a b:I) (ha:a∈ D) (hb:b∈ D) (hab:a≠b)
  (ap:ac aa a=ac aa b):
  IST.bo (insert x τ) D↔
  (∃i∈({a,b}:Finset I),(aw τ D i aa).Nonempty∧
   cG τ D i aa x):=by
 constructor
 ·intro eD
  have bu:(insert x τ).Nonempty:=Finset.insert_nonempty x τ
  have mr:D.image (ac bu)=insert x τ:=by
   convert (fv eD bu).symm
  have sW:∃ i∈ D,ac bu i=x:=by
   have sV:x∈ D.image (ac bu):=by
    rw [mr]
    exact Finset.mem_insert_self x τ
   exact Finset.mem_image.mp sV
  obtain ⟨i,dZ,j1⟩:=sW
  have r5:ba (insert x τ) D:=by
   unfold ba
   constructor
   ·exact eD
   ·rw [Finset.card_insert_of_notMem mA,an.2]
  have jC:Set.InjOn (ac bu) (D:Set I):=by
   apply Finset.injOn_of_card_image_eq
   rw [mr,r5.2]
  have fl:∀ k∈ D,k≠i→ cN k (ac aa k) x:=by
   intros k c2 c3
   have sk:
     ac bu k=ac aa k∨ac bu k=x:=by
    simpa only using nP τ aa x k
   have jI:ac bu k≠x:=by
    intro ap
    have dW:Set.InjOn (ac bu) (D:Set I):=jC
    have tS:i∈ D:=dZ
    have t1:k∈ D:=c2
    have sm:ac bu i=x:=j1
    exact c3 (dW tS t1 (sm.trans ap.symm)).symm
   let:=IST k
   have sl:ac bu k=ac aa k:=by
    cases sk with
    | inl h=> exact h
    | inr h=> exact absurd h jI
   apply lt_of_le_of_ne
   ·have g3:bg k (ac bu k) x:=by
     apply @Finset.min'_le _ (IST k)
     exact Finset.mem_insert_self x τ
    rw [sl] at g3
    exact g3
   ·exact fun rI=> mA (rI ▸ Finset.min'_mem τ aa)
  have yD:bg i x (ac aa i):=by
   let:=IST i
   rw [← j1]
   unfold ac
   apply Finset.min'_le
   ·exact Finset.mem_insert_of_mem (Finset.min'_mem _ aa)
  have rL:i∈({a,b}:Finset I):=by
   by_cases hik:i=a∨i=b
   ·simp [hik]
   ·push Not at hik
    obtain ⟨hia,hib⟩:=hik
    have mw:∀ k∈ D,k≠i→ ac bu k=ac aa k:=by
     intros k c2 c3
     have jt:
       ac bu k=ac aa k∨ac bu k=x:=by
      simpa only using nP τ aa x k
     have jI:ac bu k≠x:=by
      intro rH
      exact c3 (jC c2 dZ (rH.trans j1.symm))
     cases jt with
     | inl h=> exact h
     | inr h=> exact absurd h jI
    have sg:ac bu a=ac aa a:=mw a ha (Ne.symm hia)
    have sh:ac bu b=ac aa b:=mw b hb (Ne.symm hib)
    have rk:ac bu a=ac bu b:=by
     rw [sg,sh,ap]
    exact (hab (jC ha hb rk)).elim
  use i,rL
  constructor
  ·have sA:(aw τ D i aa).Nonempty:=by
    use x
    unfold aw
    apply Set.mem_ofPred.mpr
    intro k c2 c3
    exact fl k c2 c3
   exact sA
  ·unfold cG
   constructor
   ·unfold aw
    apply Set.mem_ofPred.mpr
    intro k c2 c3
    exact fl k c2 c3
   ·intros y hy
    let:=IST i
    unfold aw at hy
    simp at hy
    obtain ⟨k,dj,mH⟩:=eD y
    by_cases hik:k=i
    ·subst hik
     exact mH x (Finset.mem_insert_self x τ)
    ·have r7:cN k (ac aa k) y:=hy k dj hik
     have sx:ac aa k∈τ:=by
      unfold ac
      exact @Finset.min'_mem _ (IST k) _ aa
     have sy:ac aa k∈ insert x τ:=Finset.mem_insert_of_mem sx
     have r6:bg k y (ac aa k):=mH (ac aa k) sy
     let:=IST k
     exact absurd (lt_of_lt_of_le r7 r6) (lt_irrefl _)
 ·rintro ⟨i,tT,dV,mF⟩
  have g7:x∈ aw τ D i aa:=mF.1
  unfold bo
  intro y
  have rs:=an.1
  obtain ⟨k,dj,di⟩:=rs y
  by_cases mg:k=i
  ·subst mg
   have dj:k∈ D:=by
    cases Finset.mem_insert.mp tT with
    | inl h9=> rwa [h9]
    | inr j5=> have:k=b:=Finset.mem_singleton.mp j5; rw [this]; exact hb
   let:=IST k
   by_cases g8:bg k y x
   ·use k,dj
    intro z hz
    cases Finset.mem_insert.mp hz with
    | inl eM=> rw [eM]; exact g8
    | inr f6=> exact di z f6
   ·have sY:cN k x y:=lt_of_not_ge g8
    have jR:y∉aw τ D k aa:=by
     intro s2
     have g8:bg k y x:=mF.2 y s2
     exact not_le.mpr sY g8
    simp [aw] at jR
    push Not at jR
    obtain ⟨j,m4,tZ,m6⟩:=jR
    use j,m4
    intro z hz
    cases Finset.mem_insert.mp hz with
    | inl eM=>
     rw [eM]
     let:=IST j
     have fl:cN j (ac aa j) x:=g7 j m4 tZ
     have eL:bg j y (ac aa j):=le_of_not_gt m6
     exact le_of_lt (lt_of_le_of_lt eL fl)
    | inr f6=>
     let:=IST j
     have eL:bg j y (ac aa j):=le_of_not_gt m6
     have sv:bg j (ac aa j) z:=Finset.min'_le τ z f6
     exact le_trans eL sv
  ·use k,dj
   intro z hz
   cases Finset.mem_insert.mp hz with
   | inl eM=>
    rw [eM]
    let:=IST k
    have eL:bg k y (ac aa k):=di (ac aa k) (Finset.min'_mem τ aa)
    have fl:cN k (ac aa k) x:=g7 k dj mg
    exact le_of_lt (lt_of_le_of_lt eL fl)
   | inr f6=>
    exact di z f6
omit [Inhabited T][DecidableEq T] in
lemma oz [Fintype T] (τ:Finset T) (D:Finset I) (a b:I)
  (aa:τ.Nonempty) (an:IST.bK τ D)
  (ha:a∈ D) (hb:b∈ D) (hab:a≠b)
  (ap:ac aa a=ac aa b):
  aw τ D a aa∩aw τ D b aa=∅:=by
 ext y
 simp only [Set.mem_inter_iff,Set.mem_empty_iff_false]
 constructor
 ·intro ⟨jB,l8⟩
  unfold aw at jB l8
  have rd:b≠a:=hab.symm
  have si:cN b (ac aa b) y:=jB b hb rd
  have mu:cN a (ac aa a) y:=l8 a ha hab
  rw [ap] at mu
  obtain ⟨k,dj,di⟩:=an.1 y
  have sj:ac aa b∈τ:=by
   unfold ac
   exact @Finset.min'_mem _ (IST b) _ aa
  have mI:bg k y (ac aa b):=di (ac aa b) sj
  by_cases h9:k=a
  ·subst h9
   let:=IST k
   exact not_le.mpr mu mI
  ·by_cases j5:k=b
   ·subst j5
    let:=IST k
    exact not_le.mpr si mI
   ·have sr:cN k (ac aa k) y:=jB k dj h9
    have ss:ac aa k∈τ:=by
     unfold ac
     exact @Finset.min'_mem _ (IST k) _ aa
    have s3:bg k y (ac aa k):=di (ac aa k) ss
    let:=IST k
    exact not_le.mpr sr s3
 ·intro h
  exact False.elim h
omit [Inhabited T][DecidableEq T] in
lemma gm [Fintype T] (τ:Finset T) (D:Finset I) (i a b:I)
  (an:IST.bK τ D) (aa:τ.Nonempty)
  (aG:a∈ D) (aH:b∈ D) (hab:a≠b)
  (aI:ac aa a=ac aa b)
  (dV:(aw τ D i aa).Nonempty)
  (rO:i=a∨i=b):
  bx τ D i aa dV∉τ:=by
 let m_i:=bx τ D i aa dV
 have ml:cG τ D i aa m_i:=
  eR τ D i aa dV
 intro r8
 obtain ⟨k,c2,di⟩:=an.1 m_i
 by_cases m8:k=i
 ·subst m8
  have r9:bg k m_i (ac aa k):=di (ac aa k) (by
   unfold ac
   exact @Finset.min'_mem _ (IST k) _ aa)
  have mh:m_i=ac aa k:=by
   let:=IST k
   have st:bg k (ac aa k) m_i:=Finset.min'_le τ m_i r8
   exact le_antisymm r9 st
  have fj:m_i∈ aw τ D k aa:=ml.1
  unfold aw at fj
  cases rO with
  | inl tO=>
   subst tO
   have mv:cN b (ac aa b) m_i:=fj b aH hab.symm
   rw [mh,aI] at mv
   let:=IST b
   exact lt_irrefl (ac aa b) mv
  | inr tP=>
   subst tP
   have ms:cN a (ac aa a) m_i:=fj a aG hab
   rw [mh,← aI] at ms
   let:=IST a
   exact lt_irrefl (ac aa a) ms
 ·have fj:m_i∈ aw τ D i aa:=ml.1
  unfold aw at fj
  have sn:cN k (ac aa k) m_i:=fj k c2 m8
  have sa:bg k m_i (ac aa k):=di (ac aa k) (by
   unfold ac
   exact @Finset.min'_mem _ (IST k) _ aa)
  let:=IST k
  exact not_le.mpr sn sa
omit [Inhabited T] in
lemma v5 [Fintype T] (τ:Finset T) (D:Finset I) (C:Finset I)
  (a b j:I) (_h_door:IST.bK τ D) (aa:τ.Nonempty)
  (aG:a∈ D) (aH:b∈ D) (hab:a≠b)
  (aI:ac aa a=ac aa b)
  (fh:IST.bo τ C) (sE:C.card=τ.card)
  (_hj_not_mem:j∉C) (f9:D=insert j C):
  j∈({a,b}:Finset I):=by
 by_contra jJ
 simp only [Finset.mem_insert,Finset.mem_singleton] at jJ
 push Not at jJ
 obtain ⟨tX,tY⟩:=jJ
 have s8:a∈ C:=by
  have mO:a∈ D:=aG
  rw [f9] at mO
  cases Finset.mem_insert.mp mO with
  | inl ap=> exact absurd ap (Ne.symm tX)
  | inr fk=> exact fk
 have tg:b∈ C:=by
  have mS:b∈ D:=aH
  rw [f9] at mS
  cases Finset.mem_insert.mp mS with
  | inl ap=> exact absurd ap (Ne.symm tY)
  | inr fk=> exact fk
 have r0:Set.InjOn (ac aa) (C:Set I):=by
  apply Finset.injOn_of_card_image_eq
  have sN:τ=C.image (ac aa):=by
   convert fv fh aa
  rw [←sN]
  exact sE.symm
 exact hab (r0 s8 tg aI)
omit [Inhabited T] [DecidableEq T] [DecidableEq I] in
lemma iw [Fintype T] (τ:Finset T) (D:Finset I) (i:I)
  (aa:τ.Nonempty) (dV:(aw τ D i aa).Nonempty)
  (x:T) (mG:cG τ D i aa x):
  x=bx τ D i aa dV:=by
 let m_i:=bx τ D i aa dV
 have mq:cG τ D i aa m_i:=
  eR τ D i aa dV
 let:=IST i
 have g7:x∈ aw τ D i aa:=mG.1
 have sd:m_i∈ aw τ D i aa:=mq.1
 have sX:bg i x m_i:=mq.2 x g7
 have sf:bg i m_i x:=mG.2 m_i sd
 exact le_antisymm sX sf
omit [Inhabited T] in
lemma iL [Fintype T]
  (τ:Finset T) (D:Finset I) (a b i:I)
  (an:IST.bK τ D) (aa:τ.Nonempty)
  (aG:a∈ D) (aH:b∈ D) (hab:a≠b)
  (aI:ac aa a=ac aa b)
  (hi:i=a∨i=b) (hMi:(aw τ D i aa).Nonempty):
  IST.ba (insert (bx τ D i aa hMi) τ) D∧
   aX τ D (insert (bx τ D i aa hMi) τ) D:=by
 have j8:bx τ D i aa hMi∉τ:=
  gm τ D i a b an aa aG aH hab
   aI hMi hi
 have gb:i∈({a,b}:Finset I):=by
  simpa only [Finset.mem_insert,Finset.mem_singleton] using hi
 have cD:
   IST.bo (insert (bx τ D i aa hMi) τ) D:=
  (nC τ D (bx τ D i aa hMi)
   an aa
   j8 a b aG aH hab aI).2
   ⟨i,gb,hMi,eR τ D i aa hMi⟩
 have eO:IST.ba (insert (bx τ D i aa hMi) τ) D:=by
  refine ⟨cD,?_⟩
  rw [Finset.card_insert_of_notMem j8,an.2]
 exact ⟨eO,aX.idoor cD an _ j8 rfl rfl⟩
omit [Inhabited T] in
lemma iK [Fintype T]
  (τ:Finset T) (D:Finset I) (a b i:I)
  (an:IST.bK τ D) (aa:τ.Nonempty)
  (aG:a∈ D) (aH:b∈ D) (hab:a≠b)
  (aI:ac aa a=ac aa b)
  (dZ:i∈ D) (hi:i=a∨i=b)
  (hMi:aw τ D i aa=∅):
  IST.ba τ (D.erase i)∧aX τ D τ (D.erase i):=by
 have cD:IST.bo τ (D.erase i):=
  (nB τ D an aa i dZ).2
   ⟨a,b,aG,aH,hab,aI,hi,hMi⟩
 have eO:IST.ba τ (D.erase i):=by
  refine ⟨cD,?_⟩
  rw [Finset.card_erase_of_mem dZ,an.2]
  omega
 exact ⟨eO,aX.odoor cD an i (Finset.notMem_erase i D) rfl
  (Finset.insert_erase dZ).symm⟩
omit [Inhabited T] in
lemma io [Fintype T]
  (τ:Finset T) (D:Finset I) (a b:I)
  (an:IST.bK τ D) (aa:τ.Nonempty)
  (aG:a∈ D) (aH:b∈ D) (hab:a≠b)
  (aI:ac aa a=ac aa b)
  (σ:Finset T) (C:Finset I) (aQ:IST.ba σ C)
  (bT:aX τ D σ C):
  (∃x i,x∉τ∧i∈({a,b}:Finset I)∧
   (aw τ D i aa).Nonempty∧
   cG τ D i aa x∧
   σ=insert x τ∧C=D)∨
  (∃i,i∈({a,b}:Finset I)∧aw τ D i aa=∅∧
   σ=τ∧C=D.erase i):=by
 cases bT with
 | idoor cD _ x nw fi lZ=>
   have hX:IST.bo (insert x τ) D:=by
    simpa only [fi,lZ] using cD
   obtain ⟨i,gb,hMi,bk⟩:=
    (nC τ D x an aa nw
     a b aG aH hab
     aI).1 hX
   exact Or.inl ⟨x,i,nw,gb,hMi,bk,fi.symm,lZ.symm⟩
 | odoor cD _ i m1 jO fi=>
   have hX:IST.bo τ C:=by
    simpa only [jO] using cD
   have bv:C.card=τ.card:=by
    simpa only [jO] using aQ.2
   have dZ:i∈ D:=by
    rw [fi]
    exact Finset.mem_insert_self i C
   have gb:i∈({a,b}:Finset I):=
    v5 τ D C a b i an aa aG aH hab
     aI hX bv m1 fi
   have hC:C=D.erase i:=by
    rw [fi]
    exact (Finset.erase_insert m1).symm
   have tF:IST.bo τ (D.erase i):=by
    simpa only [← hC] using hX
   obtain ⟨_,_,_,_,_,_,_,hMi⟩:=
    (nB τ D an aa i dZ).1 tF
   exact Or.inr ⟨i,gb,hMi,jO.symm,hC⟩
omit [Inhabited T] in
lemma uX [Fintype T]
  (τ:Finset T) (D:Finset I) (a b:I)
  (an:IST.bK τ D) (aa:τ.Nonempty)
  (aG:a∈ D) (aH:b∈ D) (hab:a≠b)
  (aI:ac aa a=ac aa b)
  (hMa:(aw τ D a aa).Nonempty)
  (hMb:(aw τ D b aa).Nonempty)
  (σ:Finset T) (C:Finset I) (aQ:IST.ba σ C)
  (bT:aX τ D σ C):
  (σ=insert (bx τ D a aa hMa) τ∧C=D)∨
   (σ=insert (bx τ D b aa hMb) τ∧C=D):=by
 rcases io τ D a b an aa aG aH hab
   aI σ C aQ bT with ez | eA
 ·obtain ⟨x,i,_,hi,_,bk,hσ,hC⟩:=ez
  rcases Finset.mem_insert.mp hi with hi | hi
  ·subst i
   left
   exact ⟨by simpa only [iw τ D a aa hMa x bk] using hσ,hC⟩
  ·have hi:i=b:=Finset.mem_singleton.mp hi
   subst i
   right
   exact ⟨by simpa only [iw τ D b aa hMb x bk] using hσ,hC⟩
 ·obtain ⟨i,hi,hMi,_,_⟩:=eA
  rcases Finset.mem_insert.mp hi with hi | hi
  ·subst i
   exact ((Set.not_nonempty_iff_eq_empty.mpr hMi) hMa).elim
  ·have hi:i=b:=Finset.mem_singleton.mp hi
   subst i
   exact ((Set.not_nonempty_iff_eq_empty.mpr hMi) hMb).elim
omit [Inhabited T] in
lemma uY [Fintype T]
  (τ:Finset T) (D:Finset I) (a b:I)
  (an:IST.bK τ D) (aa:τ.Nonempty)
  (aG:a∈ D) (aH:b∈ D) (hab:a≠b)
  (aI:ac aa a=ac aa b)
  (hMa:(aw τ D a aa).Nonempty)
  (hMb:aw τ D b aa=∅)
  (σ:Finset T) (C:Finset I) (aQ:IST.ba σ C)
  (bT:aX τ D σ C):
  (σ=insert (bx τ D a aa hMa) τ∧C=D)∨
   (σ=τ∧C=D.erase b):=by
 rcases io τ D a b an aa aG aH hab
   aI σ C aQ bT with ez | eA
 ·obtain ⟨x,i,_,hi,hMi,bk,hσ,hC⟩:=ez
  rcases Finset.mem_insert.mp hi with hi | hi
  ·subst i
   left
   exact ⟨by simpa only [iw τ D a aa hMa x bk] using hσ,hC⟩
  ·have hi:i=b:=Finset.mem_singleton.mp hi
   subst i
   exact ((Set.not_nonempty_iff_eq_empty.mpr hMb) hMi).elim
 ·obtain ⟨i,hi,hMi,hσ,hC⟩:=eA
  rcases Finset.mem_insert.mp hi with hi | hi
  ·subst i
   exact ((Set.not_nonempty_iff_eq_empty.mpr hMi) hMa).elim
  ·have hi:i=b:=Finset.mem_singleton.mp hi
   subst i
   exact Or.inr ⟨hσ,hC⟩
omit [Inhabited T] in
lemma uZ [Fintype T]
  (τ:Finset T) (D:Finset I) (a b:I)
  (an:IST.bK τ D) (aa:τ.Nonempty)
  (aG:a∈ D) (aH:b∈ D) (hab:a≠b)
  (aI:ac aa a=ac aa b)
  (hMa:aw τ D a aa=∅)
  (hMb:(aw τ D b aa).Nonempty)
  (σ:Finset T) (C:Finset I) (aQ:IST.ba σ C)
  (bT:aX τ D σ C):
  (σ=insert (bx τ D b aa hMb) τ∧C=D)∨
   (σ=τ∧C=D.erase a):=by
 rcases io τ D a b an aa aG aH hab
   aI σ C aQ bT with ez | eA
 ·obtain ⟨x,i,_,hi,hMi,bk,hσ,hC⟩:=ez
  rcases Finset.mem_insert.mp hi with hi | hi
  ·subst i
   exact ((Set.not_nonempty_iff_eq_empty.mpr hMa) hMi).elim
  ·have hi:i=b:=Finset.mem_singleton.mp hi
   subst i
   left
   exact ⟨by simpa only [iw τ D b aa hMb x bk] using hσ,hC⟩
 ·obtain ⟨i,hi,hMi,hσ,hC⟩:=eA
  rcases Finset.mem_insert.mp hi with hi | hi
  ·subst i
   exact Or.inr ⟨hσ,hC⟩
  ·have hi:i=b:=Finset.mem_singleton.mp hi
   subst i
   exact ((Set.not_nonempty_iff_eq_empty.mpr hMi) hMb).elim
omit [Inhabited T] in
lemma uW [Fintype T]
  (τ:Finset T) (D:Finset I) (a b:I)
  (an:IST.bK τ D) (aa:τ.Nonempty)
  (aG:a∈ D) (aH:b∈ D) (hab:a≠b)
  (aI:ac aa a=ac aa b)
  (hMa:aw τ D a aa=∅)
  (hMb:aw τ D b aa=∅)
  (σ:Finset T) (C:Finset I) (aQ:IST.ba σ C)
  (bT:aX τ D σ C):
  (σ=τ∧C=D.erase a)∨(σ=τ∧C=D.erase b):=by
 rcases io τ D a b an aa aG aH hab
   aI σ C aQ bT with ez | eA
 ·obtain ⟨_,i,_,hi,hMi,_,_,_⟩:=ez
  rcases Finset.mem_insert.mp hi with hi | hi
  ·subst i
   exact ((Set.not_nonempty_iff_eq_empty.mpr hMa) hMi).elim
  ·have hi:i=b:=Finset.mem_singleton.mp hi
   subst i
   exact ((Set.not_nonempty_iff_eq_empty.mpr hMb) hMi).elim
 ·obtain ⟨i,hi,_,hσ,hC⟩:=eA
  rcases Finset.mem_insert.mp hi with hi | hi
  ·subst i
   exact Or.inl ⟨hσ,hC⟩
  ·have hi:i=b:=Finset.mem_singleton.mp hi
   subst i
   exact Or.inr ⟨hσ,hC⟩
omit [Inhabited T] in
lemma u5 [Fintype T] (τ:Finset T) (D:Finset I)
  (r2:IST.iq τ D):
  ∃ (σ₁ σ₂:Finset T) (C₁ C₂:Finset I),
   (σ₁,C₁)≠(σ₂,C₂)∧
   IST.ba σ₁ C₁∧
   IST.ba σ₂ C₂∧
   aX τ D σ₁ C₁∧
   aX τ D σ₂ C₂∧
   (∀σ C,IST.ba σ C→ aX τ D σ C→
    (σ=σ₁∧C=C₁)∨(σ=σ₂∧C=C₂)):=by
 obtain ⟨an,aa⟩:=r2
 have dF:D.card=τ.card+1:=an.2
 have jx:D.card=(D.image (ac aa)).card+1:=by
  have eD:IST.bo τ D:=an.1
  have jy:D.image (ac aa)=τ:=by
   convert (fv eD aa).symm
  rw [dF,jy]
 obtain ⟨a,b,aG,aH,aI,hab,_⟩:=ki D (ac aa) jx
 have jv:aw τ D a aa∩aw τ D b aa=∅:=
  oz τ D a b aa an aG aH hab aI
 by_cases cZ:(aw τ D a aa).Nonempty
 ·by_cases cq:(aw τ D b aa).Nonempty
  ·let m_a:=bx τ D a aa cZ
   let m_b:=bx τ D b aa cq
   have mj:cG τ D a aa m_a:=
    eR τ D a aa cZ
   have mn:cG τ D b aa m_b:=
    eR τ D b aa cq
   have sb:m_a≠m_b:=by
    intro ap
    have mi:m_a∈ aw τ D a aa:=mj.1
    have sc:m_b∈ aw τ D b aa:=mn.1
    rw [ap] at mi
    have ma:m_b∈ aw τ D a aa∩aw τ D b aa:=
     ⟨mi,sc⟩
    rw [jv] at ma
    exact Set.notMem_empty m_b ma
   have jH:m_a∉τ:=
    gm τ D a a b an aa aG aH hab aI cZ (Or.inl rfl)
   have mo:m_b∉τ:=
    gm τ D b a b an aa aG aH hab aI cq (Or.inr rfl)
   obtain ⟨eI,eE⟩:=
    iL τ D a b a an aa aG aH hab
     aI (Or.inl rfl) cZ
   obtain ⟨eJ,eF⟩:=
    iL τ D a b b an aa aG aH hab
     aI (Or.inr rfl) cq
   use insert m_a τ,insert m_b τ,D,D
   constructor
   ·intro dH
    have ap:insert m_a τ=insert m_b τ:=congr_arg Prod.fst dH
    have:m_a=m_b:=by
     have f3:m_a∈ insert m_a τ:=Finset.mem_insert_self m_a τ
     rw [ap] at f3
     cases Finset.mem_insert.mp f3 with
     | inl h=> exact h
     | inr h=> exact absurd h jH
    exact sb this
   constructor
   ·exact eI
   constructor
   ·exact eJ
   constructor
   ·exact eE
   constructor
   ·exact eF
   ·intros σ C aQ bT
    simpa only [m_a,m_b] using
     uX τ D a b an aa aG aH
      hab aI cZ cq σ C aQ bT
  ·let m_a:=bx τ D a aa cZ
   have mj:cG τ D a aa m_a:=
    eR τ D a aa cZ
   have jH:m_a∉τ:=
    gm τ D a a b an aa aG aH hab aI cZ (Or.inl rfl)
   have fU:aw τ D b aa=∅:=Set.not_nonempty_iff_eq_empty.mp cq
   obtain ⟨eI,eE⟩:=
    iL τ D a b a an aa aG aH hab
     aI (Or.inl rfl) cZ
   obtain ⟨eJ,eF⟩:=
    iK τ D a b b an aa aG aH hab
     aI aH (Or.inr rfl) fU
   use insert m_a τ,τ,D,D.erase b
   constructor
   ·intro dH
    have ap:insert m_a τ=τ:=congr_arg Prod.fst dH
    have f3:m_a∈ insert m_a τ:=Finset.mem_insert_self m_a τ
    rw [ap] at f3
    exact jH f3
   constructor
   ·exact eI
   constructor
   ·exact eJ
   constructor
   ·exact eE
   constructor
   ·exact eF
   ·intros σ C aQ bT
    simpa only [m_a] using
     uY τ D a b an aa aG aH
      hab aI cZ fU σ C aQ bT
 ·have gY:aw τ D a aa=∅:=Set.not_nonempty_iff_eq_empty.mp cZ
  by_cases cq:(aw τ D b aa).Nonempty
  ·let m_b:=bx τ D b aa cq
   have mn:cG τ D b aa m_b:=
    eR τ D b aa cq
   have mo:m_b∉τ:=
    gm τ D b a b an aa aG aH hab aI cq (Or.inr rfl)
   obtain ⟨eJ,eF⟩:=
    iL τ D a b b an aa aG aH hab
     aI (Or.inr rfl) cq
   obtain ⟨eI,eE⟩:=
    iK τ D a b a an aa aG aH hab
     aI aG (Or.inl rfl) gY
   use insert m_b τ,τ,D,D.erase a
   constructor
   ·intro dH
    have ap:insert m_b τ=τ:=congr_arg Prod.fst dH
    have mm:m_b∈ insert m_b τ:=Finset.mem_insert_self m_b τ
    rw [ap] at mm
    exact mo mm
   constructor
   ·exact eJ
   constructor
   ·exact eI
   constructor
   ·exact eF
   constructor
   ·exact eE
   ·intros σ C aQ bT
    simpa only [m_b] using
     uZ τ D a b an aa aG aH
      hab aI gY cq σ C aQ bT
  ·have fU:aw τ D b aa=∅:=Set.not_nonempty_iff_eq_empty.mp cq
   obtain ⟨eJ,eF⟩:=
    iK τ D a b b an aa aG aH hab
     aI aH (Or.inr rfl) fU
   obtain ⟨eI,eE⟩:=
    iK τ D a b a an aa aG aH hab
     aI aG (Or.inl rfl) gY
   use τ,τ,D.erase b,D.erase a
   constructor
   ·intro dH
    have rJ:D.erase b=D.erase a:=congr_arg Prod.snd dH
    have lW:a∈ D.erase b:=Finset.mem_erase.mpr ⟨hab,aG⟩
    rw [rJ] at lW
    exact (Finset.notMem_erase a D) lW
   constructor
   ·exact eJ
   constructor
   ·exact eI
   constructor
   ·exact eF
   constructor
   ·exact eE
   ·intros σ C aQ bT
    rcases uW τ D a b an aa aG
      aH hab aI gY fU σ C aQ bT with
     hA | hB
    ·exact Or.inr hA
    ·exact Or.inl hB
end KeyLemma
section Scarf
open Classical
variable (c:T→ I) (σ:Finset T) (C:Finset I)
def c5:Prop:=IST.cg σ C∧σ.image c=C
def bZ:Prop:=IST.cg σ C∧(C \ σ.image c).card=1
def b0 (i:I) (σ:Finset T) (C:Finset I):Prop:=IST.cg σ C∧(C \ (σ.image c))={i}
variable {c σ C} {i:I}
omit [Inhabited T] [DecidableEq T] in
lemma v0 (h1:b0 c i σ C):¬ IST.c5 c σ C:=by
 intro h
 unfold b0 at h1
 unfold c5 at h
 have l2:=h1.2
 have dG:σ.image c≠C:=by
  intro ap
  rw [←ap,Finset.sdiff_self] at l2
  have mC:({i}:Finset I).Nonempty:=Finset.singleton_nonempty i
  rw [←l2] at mC
  exact Finset.not_nonempty_empty mC
 exact dG h.2
omit [Inhabited T] [DecidableEq T] in
lemma kY (h1:b0 c i σ C):bZ c σ C:=by
 have tp:=h1.1
 have heq:=h1.2
 constructor
 ·exact tp
 ·rw [heq]
  have ap:C \ image c σ={i}:=by
   rw [heq]
  rw [←heq,ap]
  exact Finset.card_singleton i
lemma Finset.eq_of_mem_of_card_one {α:Type*} [DecidableEq α] {s:Finset α} {a:α} (fk:a∈ s) (dF:s.card=1):s={a}:=
 Finset.eq_singleton_iff_unique_mem.mpr ⟨fk,fun y hy=>
  let ⟨b,hb⟩:=Finset.card_eq_one.mp dF
  have ra:a=b:=Finset.eq_of_mem_singleton (hb ▸ fk)
  have s1:y=b:=Finset.eq_of_mem_singleton (hb ▸ hy)
  s1.trans ra.symm⟩
omit [Inhabited T] [DecidableEq T] in
lemma oA (h:ct σ C):bZ c σ C:=by
 cases h with
 | intro hd he=>
  unfold bZ
  unfold cg
  constructor
  ·exact hd.1
  ·rw [he]
   have rT:Finset.image c Finset.empty=Finset.empty:=Finset.image_empty c
   rw [rT]
   have rq:Disjoint C Finset.empty:=Finset.disjoint_empty_right C
   have sH:C \ Finset.empty=C:=Finset.sdiff_eq_self_of_disjoint rq
   rw [sH]
   unfold bK at hd
   have h1:=hd.2
   rw [he] at h1
   exact h1
omit [Inhabited T] in
lemma oB (h1:b0 c i τ D) (h2:aX τ D σ C):b0 c i σ C∨c5 c σ C:=by
 unfold b0 at h1 ⊢
 unfold c5
 have yj:=h1.left
 have lJ:=h1.right
 have mB:cg σ C:=by
  cases h2 with
  | idoor h0 _ _ _ _ _=> exact h0
  | odoor h0 _ _ _ _ _=> exact h0
 have step1_subset:C \ (σ.image c)⊆D \ (τ.image c):=by
  intro y hy
  simp only [Finset.mem_sdiff] at hy ⊢
  obtain ⟨y_in_C,y_notin_img_sigma⟩:=hy
  constructor
  ·cases h2
   ·rename_i bB; rw [bB]; exact y_in_C
   ·rename_i bB; rw [bB]; exact Finset.mem_insert_of_mem y_in_C
  ·cases h2 with
   | idoor h0 tH x sZ eK bB=>
    rw [← eK,Finset.image_insert] at y_notin_img_sigma
    simp only [Finset.mem_insert,not_or] at y_notin_img_sigma
    exact y_notin_img_sigma.2
   | odoor h0 tH j me eK bB=>
    rw [← eK] at y_notin_img_sigma
    exact y_notin_img_sigma
 have step2_D_card:(D \ (τ.image c)).card=1:=by
  have D_sdiff_eq_i:D \ (τ.image c)={i}:=by
   rw [lJ]
  rw [D_sdiff_eq_i,Finset.card_singleton]
 have step3_C_card_le:(C \ σ.image c).card≤1:=by
  rw [← step2_D_card]
  exact Finset.card_le_card step1_subset
 by_cases h:(C \ σ.image c).card=0
 ·right
  constructor
  ·exact mB
  ·have q3:C⊆σ.image c:=by
    rw [Finset.subset_iff]
    intro x hx
    by_contra hxn
    have:x∈ C \ σ.image c:=by simp [hx,hxn]
    have:(C \ σ.image c).Nonempty:=⟨x,this⟩
    have:0<(C \ σ.image c).card:=Finset.card_pos.2 this
    linarith [h]
   have aQ:ba σ C:=ir h2
   have fW:C.card=σ.card:=aQ.2
   have rW:(σ.image c).card≤ C.card:=by
    calc (σ.image c).card
     ≤ σ.card:=Finset.card_image_le
     _=C.card:=fW.symm
   exact (Finset.eq_of_subset_of_card_le q3 rW).symm
 ·left
  constructor
  ·exact mB
  ·have fY:(C \ σ.image c).card=1:=by omega
   have sM:C \ σ.image c⊆{i}:=by
    have D_sdiff_eq_i:D \ (τ.image c)={i}:=by
     rw [lJ]
    rw [← D_sdiff_eq_i]
    exact step1_subset
   have C_sdiff_eq_i:C \ σ.image c={i}:=
    Finset.eq_of_subset_of_card_le sM (by rw [fY,Finset.card_singleton])
   have yw:i∉σ.image c:=by
    have rN:i∈ C \ σ.image c:=by rw [C_sdiff_eq_i]; simp
    exact (Finset.mem_sdiff.mp rN).2
   exact C_sdiff_eq_i
omit [Inhabited T] in
lemma nE (cf:bZ c τ D) (an:aX τ D σ C) (sF:b0 c i σ C):b0 c i τ D:=by
 constructor
 ·exact cf.1
 ·have sL:C \ image c σ⊆D \ image c τ:=by
   intro y hy
   simp only [Finset.mem_sdiff] at hy ⊢
   obtain ⟨y_in_C,y_notin_img_sigma⟩:=hy
   constructor
   ·cases an with
    | idoor h0 _ _ _ _ bB=> rw [bB]; exact y_in_C
    | odoor h0 _ _ _ _ bB=> rw [bB]; exact Finset.mem_insert_of_mem y_in_C
   ·cases an with
    | idoor h0 _ x _ eK _=>
     rw [← eK,Finset.image_insert] at y_notin_img_sigma
     simp only [Finset.mem_insert,not_or] at y_notin_img_sigma
     exact y_notin_img_sigma.2
    | odoor h0 _ _ _ eK _=>
     rw [← eK] at y_notin_img_sigma
     exact y_notin_img_sigma
  have rM:i∈ D \ image c τ:=sL (sF.2 ▸ Finset.mem_singleton_self i)
  have fY:(D \ image c τ).card=1:=cf.2
  exact Finset.eq_of_mem_of_card_one rM fY
omit [Inhabited T] [DecidableEq T] in
lemma pm (h:bZ c σ D):#σ=#(image c σ)∨#σ=#(image c σ)+1:=by
 unfold bZ at h
 rcases h with ⟨c0,fm⟩
 let img:=image c σ
 have ri:σ.card≤ D.card:=pk c0
 have lV:=(Finset.card_sdiff_add_card_inter D img).symm
 rw [fm] at lV
 have r4:(D∩img).card≤ img.card:=card_le_card (Finset.inter_subset_right)
 have q6:D.card≤1+img.card:=by
  linarith [lV,r4]
 have rX:img.card≤σ.card:=card_image_le
 have sK:σ.card≤ img.card+1:=by
  linarith [ri,q6]
 have jL:σ.card≤ img.card∨σ.card=img.card+1:=by
  apply Nat.le_or_eq_of_le_succ
  exact sK
 cases jL with
 | inl g3=>
  left
  exact le_antisymm g3 rX
 | inr ap=>
  right
  exact ap
section ImageErase
variable {T I:Type*} [DecidableEq T] [DecidableEq I]
lemma kh
 (σ:Finset T) (c:T→ I) {z:T}
 (_:z∈σ)
 (uniq:∀ ⦃w⦄,w∈σ→ c w=c z→ w=z):
 (σ.erase z).image c=(σ.image c).erase (c z):=by
 ext i
 constructor
 ·intro hi
  rcases Finset.mem_image.mp hi with ⟨w,uu,rfl⟩
  rcases Finset.mem_erase.mp uu with ⟨kg,fs⟩
  have sz:c w≠c z:=by
   intro ap
   have:=uniq fs ap
   exact kg this
  exact Finset.mem_erase.mpr ⟨sz,Finset.mem_image.mpr ⟨w,fs,rfl⟩⟩
 ·intro hi
  rcases Finset.mem_erase.mp hi with ⟨rP,tQ⟩
  rcases Finset.mem_image.mp tQ with ⟨w,fs,rfl⟩
  have kg:w≠z:=by
   intro ap
   apply rP
   simp [ap]
  exact Finset.mem_image.mpr ⟨w,Finset.mem_erase.mpr ⟨kg,fs⟩,rfl⟩
end ImageErase
variable (c σ C) in
abbrev du:={(τ,D) | bZ c τ D∧aX τ D σ C }
omit [DecidableEq T] [Inhabited T] IST in
lemma xV [DecidableEq T] (σ:Finset T) (c:T→ I)
  (a b z:T) (s9:a∈σ) (th:b∈σ) (uM:z∈σ)
  (ta:a≠b) (td:a≠z) (ti:b≠z)
  (f9:c a=c b) (tx:c b=c z):
  σ.card≥(σ.image c).card+2:=by
 let σ_rest:=σ \ {a,b,z}
 have sP:{a,b,z}⊆σ:=by
  intro w hw; simp at hw; rcases hw with (rfl | rfl | rfl);
  ·exact s9
  ·exact th
  ·exact uM
 have sD:σ={a,b,z}∪σ_rest:=
  (Finset.union_sdiff_of_subset sP).symm
 have jv:Disjoint ({a,b,z}:Finset T) σ_rest:=
  Finset.disjoint_sdiff
 have rj:σ.card=({a,b,z}:Finset T).card+σ_rest.card:=by
  rw [sD,Finset.card_union_of_disjoint jv]
 have sQ:({a,b,z}:Finset T).card=3:=by
  rw [Finset.card_eq_three]
  exact ⟨a,b,z,ta,td,ti,rfl⟩
 have yx:(σ.image c).card≤σ_rest.card+1:=by
  have rS:σ.image c=insert (c a) (σ_rest.image c):=by
   ext i; simp only [Finset.mem_image,Finset.mem_insert]
   constructor
   ·rintro ⟨t,ul,rfl⟩
    by_cases jN:t∈({a,b,z}:Finset T)
    ·simp at jN; rcases jN with (rfl | rfl | rfl)
     ·left; rfl
     ·left; exact f9.symm
     ·left; exact (f9.trans tx).symm
    ·right; use t; simp [σ_rest,ul,jN]
   ·rintro (rfl | ⟨t,uk,rfl⟩)
    ·use a
    ·use t; exact ⟨(Finset.mem_sdiff.mp uk).1,rfl⟩
  rw [rS]
  linarith [Finset.card_insert_le (c a) (σ_rest.image c),Finset.card_image_le (f:=c) (s:=σ_rest)]
 calc σ.card
   = 3+σ_rest.card:=by rw [rj,sQ]
  _=σ_rest.card+3:=by ring
  _=(σ_rest.card+1)+2:=by ring
  _≥(σ.image c).card+2:=by omega
omit [DecidableEq T] [Inhabited T] IST in
lemma nA [DecidableEq T] (σ:Finset T) (c:T→ I)
  (x y:T) (_hx_in_σ:x∈σ) (il:y∈σ) (ik:x≠y)
  (hO:c x=c y):
  (σ.erase x).image c=σ.image c:=by
 ext z
 simp only [Finset.mem_image]
 constructor
 ·rintro ⟨w,uv,rfl⟩
  exact ⟨w,(Finset.mem_erase.mp uv).2,rfl⟩
 ·rintro ⟨w,fs,rfl⟩
  by_cases hwx:w=x
  ·subst w
   exact ⟨y,Finset.mem_erase.mpr ⟨ik.symm,il⟩,hO.symm⟩
  ·exact ⟨w,Finset.mem_erase.mpr ⟨hwx,fs⟩,rfl⟩
omit [DecidableEq T] [Inhabited T] IST in
lemma uU [DecidableEq T] (σ:Finset T) (c:T→ I)
  (x y:T) (ft:x∈σ) (il:y∈σ) (ik:x≠y) (hO:c x=c y):
  (σ.erase x).image c=σ.image c∧(σ.erase y).image c=σ.image c:=by
 exact ⟨
  nA σ c x y ft il ik hO,
  nA σ c y x il ft ik.symm hO.symm⟩
omit [DecidableEq T] [Inhabited T] in
lemma nD [DecidableEq T] (σ:Finset T) (C:Finset I)
  (x:T) (aQ:ba σ C) (ft:x∈σ):
  aX (σ.erase x) C σ C:=by
 apply aX.idoor aQ.1
 ·constructor
  ·exact fL σ (σ.erase x) C (Finset.erase_subset x σ) aQ.1
  ·rw [aQ.2]
   rw [Finset.card_erase_of_mem ft]
   exact (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨x,ft⟩)).symm
 ·exact Finset.notMem_erase x σ
 ·exact Finset.insert_erase ft
 ·rfl
omit [DecidableEq T] [Inhabited T] in
lemma uV [DecidableEq T]
  (aQ:ba σ C) (cf:bZ c σ C)
  (dF:σ.card=(σ.image c).card+1):
  σ.image c⊆C:=by
 have yq:C.card=(σ.image c).card+1:=by
  rw [aQ.2,dF]
 have q2:
   C.card=(C \ σ.image c).card+(C∩σ.image c).card:=
  (Finset.card_sdiff_add_card_inter C (σ.image c)).symm
 rw [cf.2] at q2
 have rV:(σ.image c).card=(C∩σ.image c).card:=by
  omega
 have r3:C∩σ.image c=σ.image c:=
  Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [rV])
 rwa [Finset.inter_eq_right] at r3
omit [DecidableEq T] [Inhabited T] in
lemma p2 [DecidableEq T] (aQ:ba σ C) (cf:bZ c σ C):
 ∃ door1 door2,door1≠door2∧du c σ C={door1,door2}:=by
 have jt:=pm cf
 have fW:C.card=σ.card:=aQ.2
 have c0:cg σ C:=aQ.1
 let img:=image c σ
 cases jt with
 | inl ap=>
  have mb:Set.InjOn c ↑σ:=(Finset.card_image_iff).mp ap.symm
  have rU:(img \ C).card=1:=by
   have rh:C.card=img.card:=by linarith [fW,ap]
   have jo:=Finset.card_sdiff_add_card_inter C img
   rw [cf.2,rh] at jo
   have rY:=Finset.card_sdiff_add_card_inter img C
   rw [Finset.inter_comm] at jo
   linarith [jo,rY]
  obtain ⟨c_y,g1⟩:=Finset.card_eq_one.mp rU
  have rg:c_y∈ img:=by
   have:c_y∈ img \ C:=by rw [g1]; simp
   exact (Finset.mem_sdiff.mp this).1
  have jp:c_y∉C:=by
   have:c_y∈ img \ C:=by rw [g1]; simp
   exact (Finset.mem_sdiff.mp this).2
  obtain ⟨y,cC,rf⟩:=Finset.mem_image.mp rg
  subst rf
  have mK:∀ ⦃z⦄,z∈σ→ c z=c y→ z=y:=
   λ z hz hcz=> mb hz cC hcz
  let door1:=(σ.erase y,C)
  let door2:=(σ,insert (c y) C)
  use door1,door2
  constructor
  ·intro l3; simp [Prod.ext_iff] at l3;
   have this:=l3.1
   have:y∉σ:=Finset.erase_eq_self.mp this
   exact this cC
  ·ext ⟨τ,D⟩; constructor
   ·intro h
    rcases h with ⟨mx,f1⟩
    cases f1 with
    | idoor h0 an x uG jD dE=>
     subst dE
     have fm:=mx.2
     have dX:x∈σ:=by rw [←jD]; exact Finset.mem_insert_self x τ
     have mN:τ=σ.erase x:=by rw [←Finset.erase_insert uG,jD]
     have s0:∀ ⦃w⦄,w∈σ→ c w=c x→ w=x:=by
      intro w hw hcw
      exact mb hw dX hcw
     have jz:(τ.image c)=img.erase (c x):=by
      rw [mN]
      exact kh σ c dX s0
     rw [jz] at fm
     by_cases mE:x=y
     ·subst mE
      simp [mN,door1]
     ·have rl:c x∈ D:=by
       by_contra rn
       have l0:c x∈ img \ D:=Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem c dX,rn⟩
       rw [g1,Finset.mem_singleton] at l0
       have re:c x=c y:=by rw [l0]
       have x_in_sigma:x∈σ:=by
        have:x∈ insert x τ:=Finset.mem_insert_self x τ
        have:x∈σ:=by
         rw [←jD]
         exact Finset.mem_insert_self x τ
        exact this
       have:=mK x_in_sigma re
       exact mE this
      exfalso
      have jq:(D \ (img.erase (c x))).card=2:=by
       have rm:c x∉D \ img:=by
        intro h
        exact (Finset.mem_sdiff.mp h).2 (Finset.mem_image_of_mem c dX)
       rw [Finset.sdiff_erase rl,
        Finset.card_insert_of_notMem rm,cf.2]
      rw [jq] at fm; linarith
      | odoor h0 an j m7 jS q4=>
      subst jS; subst q4
      have fm:=mx.2
      by_cases mc:j=c y
      ·subst mc; simp; right; rfl
      ·exfalso
       have jG:j∉img:=by
        intro jE
        have md:j∈ img \ C:=Finset.mem_sdiff.mpr ⟨jE,m7⟩
        rw [g1,Finset.mem_singleton] at md
        exact mc md
       have jq:((insert j C) \ img).card=2:=by
        have jF:j∉C \ img:=fun h=>
         m7 (Finset.mem_sdiff.mp h).1
        rw [Finset.insert_sdiff_of_notMem C jG,
         Finset.card_insert_of_notMem jF,cf.2]
       rw [jq] at fm; linarith
   ·intro h
    simp at h
    rcases h with (rE | rF)
    ·have ⟨dI,bB⟩:τ=σ.erase y∧D=C:=Prod.mk.inj rE
     subst dI bB
     constructor
     ·unfold bZ
      constructor
      ·unfold cg
       exact fL _ _ D (Finset.erase_subset y σ) c0
      ·rw [kh σ c cC mK]
       have rG:D \ (image c σ).erase (c y)=D \ image c σ:=by
        ext z
        constructor
        ·intro h
         simp only [Finset.mem_sdiff,Finset.mem_erase] at h ⊢
         exact ⟨h.1,fun jA=> h.2 ⟨fun ap=> jp (ap ▸ h.1),jA⟩⟩
        ·intro h
         simp only [Finset.mem_sdiff,Finset.mem_erase] at h ⊢
         exact ⟨h.1,fun ⟨_,jA⟩=> h.2 jA⟩
       rw [rG,cf.2]
     ·apply aX.idoor
      ·exact c0
      ·constructor
       ·unfold cg
        exact fL _ _ D (Finset.erase_subset y σ) c0
       ·rw [Finset.card_erase_of_mem cC,fW]
        exact (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨y,cC⟩)).symm
      ·exact Finset.notMem_erase y σ
      ·exact Finset.insert_erase cC
      ·rfl
    ·have ⟨dI,bB⟩:τ=σ∧D=insert (c y) C:=Prod.mk.inj rF
     subst dI bB
     constructor
     ·unfold bZ
      constructor
      ·unfold cg
       unfold bo
       intro z
       obtain ⟨i,tR,yL⟩:=c0 z
       use i,Finset.mem_insert_of_mem tR
      ·have jE:c y∈ img:=Finset.mem_image_of_mem c cC
       have sI:(insert (c y) C) \ img=C \ img:=by
        rw [Finset.insert_sdiff_of_mem _ jE]
       rw [sI,cf.2]
     ·apply aX.odoor
      ·exact c0
      ·constructor
       ·apply ox τ C (insert (c y) C)
        ·exact Finset.subset_insert (c y) C
        ·exact c0
       ·rw [Finset.card_insert_of_notMem jp,fW]
      ·exact jp
      ·rfl
      ·rfl
 | inr dW=>
  have l6:image c σ⊆C:=
   uV aQ cf dW
  unfold bZ at cf
  obtain ⟨c0,g4⟩:=cf
  obtain ⟨x,y,dX,cC,ju,jQ,r1⟩:=
   ki σ c dW
  let τ₁:=σ.erase x
  let τ₂:=σ.erase y
  let door1:=(τ₁,C)
  let door2:=(τ₂,C)
  have ru:aX τ₁ C σ C:=
   nD σ C x aQ dX
  have rx:aX τ₂ C σ C:=
   nD σ C y aQ cC
  have l7:=uU σ c x y dX cC jQ ju
  have rt:bZ c τ₁ C:=by
   unfold bZ
   constructor
   ·exact fL σ τ₁ C (Finset.erase_subset x σ) c0
   ·rw [l7.1,g4]
  have rv:bZ c τ₂ C:=by
   unfold bZ
   constructor
   ·exact fL σ τ₂ C (Finset.erase_subset y σ) c0
   ·rw [l7.2,g4]
  have yt:door1≠door2:=by
   simp [door1,door2,τ₁,τ₂]
   intro ap
   have mJ:y∈σ.erase x:=by
    rw [Finset.mem_erase]
    exact ⟨jQ.symm,cC⟩
   rw [ap] at mJ
   have s4:y∉σ.erase y:=by
    rw [Finset.mem_erase]
    simp
   exact s4 mJ
  have yu:du c σ C={door1,door2}:=by
   ext ⟨τ,D⟩
   simp [du]
   constructor
   ·intro ⟨my,f0⟩
    cases f0 with
    | idoor fZ f0 z s6 g2 dE=>
     rw [dE]
     have dI:τ=σ.erase z:=by
      rw [←Finset.erase_insert s6,g2]
     rw [dI]
     have f7:z∈σ:=by
      rw [←g2]
      exact Finset.mem_insert_self z τ
     by_cases f5:z=x∨z=y
     ·rcases f5 with eM | s5
      ·left; simp [door1,τ₁,eM]
      ·right; simp [door2,τ₂,s5]
     ·exfalso
      push Not at f5
      have fX:(C \ (σ.erase z).image c).card=1:=by rw [←dE,←dI]; exact my.2
      have jr:(C \ (σ.erase z).image c).card=2:=by
       have sS:∀ w∈σ,c w=c z→ w=z:=by
        intro w hw hcw
        have ux:w∉({x,y}:Finset T):=by
         intro nr
         have tw:c y=c z:=by
          simp only [Finset.mem_insert,Finset.mem_singleton] at nr
          rcases nr with rfl | rfl
          ·exact ju.symm.trans hcw
          ·exact hcw
         have yr:
           σ.card≥(σ.image c).card+2:=
          xV σ c x y z dX cC f7
           jQ f5.1.symm f5.2.symm ju tw
         omega
        have uy:w∈σ \ {x,y}:=
         Finset.mem_sdiff.mpr ⟨hw,ux⟩
        have uO:z∈σ \ {x,y}:=
         Finset.mem_sdiff.mpr ⟨f7,by simpa using f5⟩
        exact r1 (by simpa using uy) (by simpa using uO) hcw
       have jz:(σ.erase z).image c=(σ.image c).erase (c z):=
        kh σ c f7 sS
       have ro:c z∈ C:=l6 (mem_image_of_mem c f7)
       have rp:c z∉C \ image c σ:=by simp [mem_image_of_mem c f7]
       rw [jz,Finset.sdiff_erase ro,
        Finset.card_insert_of_notMem rp,g4]
      rw [jr] at fX
      norm_num at fX
    | odoor fZ f0 j mf jS bB=>
     exfalso
     have fX:((insert j C) \ σ.image c).card=1:=by
      rw [← bB,← jS]
      exact my.2
     have jG:j∉image c σ:=fun h=> mf (l6 h)
     have jr:((insert j C) \ σ.image c).card=2:=by
      have jF:j∉C \ σ.image c:=fun h=>
       mf (Finset.mem_sdiff.mp h).1
      rw [Finset.insert_sdiff_of_notMem C jG,
       Finset.card_insert_of_notMem jF,g4]
     rw [jr] at fX
     norm_num at fX
   ·intro jL
    cases jL with
    | inl ap=>
     have:τ=τ₁∧D=C:=Prod.mk.inj ap
     rw [this.1,this.2]
     exact ⟨rt,ru⟩
    | inr ap=>
     have:τ=τ₂∧D=C:=Prod.mk.inj ap
     rw [this.1,this.2]
     exact ⟨rv,rx⟩
  use door1,door2
variable [Fintype T] [Fintype I]
variable (c) in
abbrev pD:=Finset.filter (fun (x:Finset T×Finset I)=> IST.c5 c x.1 x.2) univ
variable (c) in
abbrev co (i:I):=
 Finset.filter (fun x:(Finset T×Finset I)×(Finset T×Finset I)=>
  b0 c i x.1.1 x.1.2∧aX x.1.1 x.1.2 x.2.1 x.2.2) univ
variable (c) in
lemma qi (i:I):
  ∃ x,filter (fun x=> ct x.1.1 x.1.2) (co c i)={x}:=by
 classical
 have q8:Nonempty T:=⟨(default:T)⟩
 have q9:(Finset.univ:Finset T).Nonempty:=Finset.univ_nonempty_iff.mpr q8
 let x_max_i:T:=@Finset.max' T (IST i) Finset.univ q9
 let σ_u:Finset T:={x_max_i}
 let C_u:Finset I:={i}
 let τ_u:Finset T:=Finset.empty
 let D_u:Finset I:={i}
 let x_unique:(Finset T×Finset I)×(Finset T×Finset I):=((τ_u,D_u),(σ_u,C_u))
 have jM:ct τ_u D_u:=we i
 have sR:b0 c i τ_u D_u:=by
  constructor
  ·exact (oA (c:=c) jM).1
  ·simp only [τ_u]
   constructor
 have rz:aX τ_u D_u σ_u C_u:=by
  apply aX.idoor
  ·intro y
   use i
   constructor
   ·simp only [C_u,Finset.mem_singleton]
   ·intro x hx
    simp only [σ_u] at hx
    simp only [Finset.mem_singleton] at hx
    rw [hx]
    exact @Finset.le_max' T (IST i) Finset.univ y (Finset.mem_univ y)
  ·exact jM.1
  ·simp only [τ_u]
   exact Finset.notMem_empty x_max_i
  ·simp only [τ_u,σ_u]
   rfl
  ·rfl
 use x_unique
 ext x_gen
 simp only [mem_filter,mem_univ,mem_singleton]
 constructor
 ·intro l9
  simp at l9
  obtain ⟨rZ,eH⟩:=l9
  obtain ⟨f4,an⟩:=rZ
  obtain ⟨f1,eG⟩:=eH
  have rD:(x_gen.1.1).image c=∅:=by
   rw [eG]
   exact Finset.image_empty c
  have g6:x_gen.1.2={i}:=by
   have ap:=f4.2
   rw [rD] at ap
   simp at ap
   exact ap
  obtain ⟨_,q7⟩:=wd ⟨f1,eG⟩
  obtain ⟨j,bB⟩:=q7
  have yz:j=i:=by
   have l4:x_gen.1.2={j}:=bB
   rw [g6] at l4
   have:j∈{j}:=Finset.mem_singleton_self j
   rw [←l4] at this
   exact Finset.eq_of_mem_singleton this
  cases an with
  | idoor fZ f0 x sZ g2 dE=>
   have mL:x_gen.2.1={x}:=by
    rw [←g2,eG]
    rfl
   have sU:x=x_max_i:=by
    have fh:∀ y,bg i y x:=by
     intro y
     obtain ⟨j_dom,j3,tV⟩:=fZ y
     rw [←dE,g6] at j3
     simp at j3
     subst j3
     apply tV
     rw [mL]
     simp
    have h1:bg i x x_max_i:=@Finset.le_max' T (IST i) Finset.univ x (Finset.mem_univ x)
    have h2:bg i x_max_i x:=fh x_max_i
    exact @le_antisymm T (IST i).toPartialOrder x x_max_i h1 h2
   apply Prod.ext
   ·apply Prod.ext
    ·exact eG
    ·rw [g6]
   ·apply Prod.ext
    ·rw [mL,sU]
    ·rw [←dE,g6]
  | odoor fZ f0 j me dI q5=>
   exfalso
   have s7:x_gen.2.1=∅:=by
    rw [←dI,eG]
    rfl
   let ry:aX x_gen.1.1 x_gen.1.2 x_gen.2.1 x_gen.2.2:=
    aX.odoor fZ ⟨f1.1,f1.2⟩ j me dI q5
   have aQ:IST.ba x_gen.2.1 x_gen.2.2:=ir ry
   have mM:x_gen.2.1.Nonempty:=xy aQ
   rw [s7] at mM
   exact Finset.not_nonempty_empty mM
 ·intro ap
  rw [ap]
  simp only [true_and]
  constructor
  ·constructor
   ·exact sR
   ·exact rz
  ·exact jM
variable (c)
lemma v3 (i:I):
  Odd (filter (fun x=> ct x.1.1 x.1.2) (co c i)).card:=by
 have fY:
   (filter (fun x=> ct x.1.1 x.1.2) (co c i)).card=1:=by
  obtain ⟨x,hx⟩:=qi c i
  simp [hx]
 rw [fY]
 exact odd_one
omit [Inhabited T] in
lemma pj (c:T→ I) (i:I) (y:Finset T×Finset I)
  (gi:IST.iq y.1 y.2) (im:b0 c i y.1 y.2):
  let s:=filter (fun x=>¬ ct x.1.1 x.1.2) (co c i)
  let f:=fun (x:(Finset T×Finset I)×Finset T×Finset I)=> x.1
  (filter (fun a=> f a=y) s).card=2:=by
 obtain ⟨σ₁,σ₂,C₁,C₂,dG,yB,yC,rA,rB,sT⟩:=
  u5 y.1 y.2 gi
 let s:=filter (fun x=>¬ ct x.1.1 x.1.2) (co c i)
 let f:=fun (x:(Finset T×Finset I)×Finset T×Finset I)=> x.1
 let elem1:(Finset T×Finset I)×Finset T×Finset I:=(y,(σ₁,C₁))
 let elem2:(Finset T×Finset I)×Finset T×Finset I:=(y,(σ₂,C₂))
 have elem1_in_s:elem1∈ s:=by
  simp only [elem1,s,mem_filter]
  constructor
  ·simp only [mem_univ,true_and]
   exact ⟨im,rA⟩
  ·intro eH
   exact (Finset.nonempty_iff_ne_empty.mp gi.2) eH.2
 have elem2_in_s:elem2∈ s:=by
  simp only [elem2,s,mem_filter]
  constructor
  ·simp only [mem_univ,true_and]
   exact ⟨im,rB⟩
  ·intro eH
   exact (Finset.nonempty_iff_ne_empty.mp gi.2) eH.2
 have elems_distinct:elem1≠elem2:=by
  intro ap
  injection ap with _ dH
  exact dG dH
 have fiber_eq:filter (fun a=> f a=y) s={elem1,elem2}:=by
  ext x
  constructor
  ·intro hx
   rw [mem_filter] at hx
   obtain ⟨nx,gh⟩:=hx
   rw [mem_filter] at nx
   obtain ⟨gg,_⟩:=nx
   rw [mem_filter] at gg
   obtain ⟨_,yV,nv⟩:=gg
   have g5:x=(y,x.2):=Prod.ext_iff.mpr ⟨gh,rfl⟩
   have sG:IST.ba x.2.1 x.2.2:=ir nv
   have uE:aX y.1 y.2 x.2.1 x.2.2:=
    gh ▸ nv
   obtain lX | lY:=sT x.2.1 x.2.2 sG uE
   ·simp only [mem_insert,mem_singleton]
    left
    rw [g5]
    apply Prod.ext
    ·rfl
    ·apply Prod.ext
     ·exact lX.1
     ·exact lX.2
   ·simp only [mem_insert,mem_singleton]
    right
    rw [g5]
    apply Prod.ext
    ·rfl
    ·apply Prod.ext
     ·exact lY.1
     ·exact lY.2
  ·intro hx
   simp only [mem_insert,mem_singleton] at hx
   cases hx with
   | inl h=>
    rw [h,mem_filter]
    exact ⟨elem1_in_s,by simp [f,elem1]⟩
   | inr h=>
    rw [h,mem_filter]
    exact ⟨elem2_in_s,by simp [f,elem2]⟩
 apply Eq.trans (congrArg Finset.card fiber_eq)
 exact Finset.card_pair elems_distinct
omit [Inhabited T] in
lemma qd (i:I):
  Even (filter (fun x=>¬ ct x.1.1 x.1.2) (co c i)).card:=by
 let s:=filter (fun x=>¬ ct x.1.1 x.1.2) (co c i)
 let t:=filter (fun (x:Finset T×Finset I)=> IST.iq x.1 x.2∧b0 c i x.1 x.2) univ
 let f:=fun (x:(Finset T×Finset I)×Finset T×Finset I)=> x.1
 have fs_in_t:∀ x∈ s,f x∈ t:=by
  intro x hx
  rw [mem_filter] at hx
  obtain ⟨gg,uF⟩:=hx
  rw [mem_filter] at gg
  obtain ⟨_,uH,nu⟩:=gg
  rw [mem_filter]
  simp only [mem_univ,true_and]
  constructor
  ·unfold iq
   constructor
   ·cases nu with
    | idoor h0 h1 y jK ap dE=> exact h1
    | odoor h0 h1 j jK ap bB=> exact h1
   ·by_contra eG
    have eH:ct x.1.1 x.1.2:=by
     constructor
     ·cases nu with
      | idoor h0 h1 y jK ap dE=> exact h1
      | odoor h0 h1 j jK ap bB=> exact h1
     ·exact Finset.not_nonempty_iff_eq_empty.mp eG
    exact uF eH
  ·exact uH
 have fiber_size_two:∀ y∈ t,(filter (fun a=> f a=y) s).card=2:=by
  intro y hy
  rw [mem_filter] at hy
  obtain ⟨_,gi,im⟩:=hy
  exact pj c i y gi im
 have counteq:=Finset.card_eq_sum_card_fiberwise fs_in_t
 have sumeq:=Finset.sum_const_nat fiber_size_two
 rw [sumeq] at counteq
 rw [counteq]
 simp only [even_two,Even.mul_left]
omit [Fintype T] [Fintype I] [Inhabited T] in
variable {c} in
lemma u9 (h1:b0 c i τ D)
  (h2:aX τ D σ C):
  ¬ c5 c σ C→ b0 c i σ C:=by
 intro yA
 obtain f4 | ys:=oB h1 h2
 ·exact f4
 ·contradiction
omit [Inhabited T] in
variable {c} in
lemma pi (h0:ba σ C) (h1:b0 c i σ C):
 (filter (fun (x:(Finset T×Finset I)×Finset T×Finset I)=> x.2=(σ,C)) (co c i)).card=2:=by
  obtain ⟨door1,door2,dG,jw⟩:=p2 h0 (kY h1)
  have rK:filter (fun (x:(Finset T×Finset I)×Finset T×Finset I)=> x.2=(σ,C)) (co c i)=
            {(door1,(σ,C)),(door2,(σ,C))}:=by
   ext x
   constructor
   ·intro hx
    rw [mem_filter] at hx
    obtain ⟨l1,ap⟩:=hx
    rw [mem_filter] at l1
    obtain ⟨_,f4,an⟩:=l1
    have g5:x=(x.1,(σ,C)):=by
     rw [Prod.ext_iff]
     exact ⟨rfl,ap⟩
    rw [g5]
    simp
    have jP:x.1∈ du c σ C:=by
     simp [du]
     have sJ:x.2.1=σ:=by rw [ap]
     have h_C:x.2.2=C:=by rw [ap]
     rw [sJ,h_C] at an
     exact ⟨kY f4,an⟩
    rw [jw] at jP
    simp at jP
    exact jP
   ·intro hx
    simp at hx
    cases hx with
    | inl h=>
     rw [h,mem_filter]
     constructor
     ·rw [mem_filter]
      have gZ:door1∈ du c σ C:=by
       rw [jw]
       exact Set.mem_insert door1 {door2}
      simp [du] at gZ
      exact ⟨by simp,nE gZ.1 gZ.2 h1,gZ.2⟩
     ·rfl
    | inr h=>
     rw [h,mem_filter]
     constructor
     ·rw [mem_filter]
      have g0:door2∈ du c σ C:=by
       rw [jw]
       exact Set.mem_insert_of_mem door1 (Set.mem_singleton door2)
      simp [du] at g0
      exact ⟨by simp,nE g0.1 g0.2 h1,g0.2⟩
     ·rfl
  rw [rK]
  simp [dG]
omit [Inhabited T] in
lemma qc (i:I):
  Even (filter (fun x=>¬c5 c x.2.1 x.2.2) (co c i)).card:=by
 let s:=filter (fun x=>¬c5 c x.2.1 x.2.2) (co c i)
 let t:=filter (fun (x:Finset T×Finset I)=> IST.ba x.1 x.2∧b0 c i x.1 x.2 ) univ
 let f:=fun (x:(Finset T×Finset I)×Finset T×Finset I)=> x.2
 have fs_in_t:∀ x∈ s,f x∈ t:=by
  intro x hx;
  show x.2∈ t
  rw [mem_filter] at hx
  obtain ⟨hx1,hx2⟩:=hx
  rw [mem_filter] at hx1
  rw [mem_filter]
  refine ⟨by simp,ir hx1.2.2,?_⟩
  apply u9 hx1.2.1 hx1.2.2 hx2
 have counteq:=Finset.card_eq_sum_card_fiberwise fs_in_t
 have fiber_sizetwo:∀y∈ t,#(filter (fun a=> f a=y) s)=2:=
  by
   intro y hy
   rw [Finset.mem_filter] at hy
   obtain ⟨_,hy1,hy2⟩:=hy
   unfold s
   rw [filter_filter]
   have f2:=pi hy1 hy2
   rw [<-f2]
   congr 1
   apply filter_congr
   intro x hx
   rw [mem_filter] at hx
   obtain ⟨hx1,hx2,hx3⟩:=hx
   unfold f
   constructor
   ·simp
   ·intro h
    simp_rw [h,and_true]
    exact v0 hy2
 have sumeq:=Finset.sum_const_nat fiber_sizetwo
 rw [sumeq] at counteq
 rw [counteq]
 simp only [even_two,Even.mul_left]
lemma v4 {a b c d:ℕ}
  (h1:Odd a) (h2:Even b) (h3:Even d) (h4:a+b=c+d):Odd c:=by
 by_contra h0
 replace h0:=Nat.not_odd_iff_even.1 h0
 have oddab:=Even.odd_add h2 h1
 rw [h4] at oddab
 have evencd:=Even.add h0 h3
 exact Nat.not_odd_iff_even.2 evencd oddab
lemma v2 (i:I):Odd (Finset.filter (fun (x:(Finset T×Finset I)×Finset T×Finset I)=> c5 c x.2.1 x.2.2) (co c i)).card
:=by
 let s:=co c i
 have cardeq':=
  (Finset.card_filter_add_card_filter_not (s:=s)
   (fun x=> ct x.1.1 x.1.2)).symm
 have cardeq:=
  (Finset.card_filter_add_card_filter_not (s:=s)
   (fun x=> c5 c x.2.1 x.2.2)).symm
 apply v4 (v3 c i)
  (qd c i) (qc c i)
 rw [<-cardeq',<-cardeq]
variable [Inhabited I]
lemma pE:(IST.pD c).Nonempty:=by
 have cardpos:=Odd.pos $ v2 c default
 replace nonempty:=Finset.card_pos.1 cardpos
 obtain ⟨x,hx⟩:=nonempty
 replace hx:=(Finset.mem_filter.1 hx).2
 use x.2
 simp only [mem_filter,mem_univ,hx,and_self]
end Scarf
end e3
end Ks.Scarf
namespace Ks.aD
open Scarf Scarf.e3
variable {I X:Type*} [Fintype I] [Fintype X] {K M n k g:ℕ}
omit [Fintype I] in
lemma wU (w:X→ℕ):
  ∃ o:LinearOrder X,∀ x y,o.le x y→ w x≤ w y:=by
 let N:=Fintype.card X
 let key x:=w x*N+(Fintype.equivFin X x).val
 have mono (x y) (h:key x≤ key y):w x≤ w y:=by
  by_contra! hn
  have h₁:=Nat.mul_le_mul_right N hn
  rw [Nat.succ_mul] at h₁
  have h₂:(Fintype.equivFin X y).val< N:=(Fintype.equivFin X y).isLt
  unfold key at h
  omega
 have hi:Function.Injective key:=by
  intro x y h
  have ht:=le_antisymm (mono x y h.le) (mono y x h.ge)
  unfold key at h
  rw [ht] at h
  exact (Fintype.equivFin X).injective (Fin.ext (Nat.add_left_cancel h))
 exact ⟨LinearOrder.lift' key hi,mono⟩
lemma p1 [Nonempty I] [Nonempty X] (w:X→ I→ℕ) (c:X→ I):
  ∃ A:Finset X,A.Nonempty∧
   ∀ y,∃ i∈ A.image c,∀ x∈ A,w y i≤ w x i:=by
 let _:Inhabited I:=Classical.inhabited_of_nonempty inferInstance
 let _:Inhabited X:=Classical.inhabited_of_nonempty inferInstance
 choose o ho using fun i=> wU (fun x=> w x i)
 let _:e3 I X:=⟨o⟩
 obtain ⟨⟨A,B⟩,h⟩:=pE c
 obtain ⟨cD,he⟩:c5 c A B:=(Finset.mem_filter.mp h).2
 have hn:B.Nonempty:=k0 cD
 rw [← he] at hn
 refine ⟨A,Finset.image_nonempty.mp hn,fun y=>?_⟩
 obtain ⟨i,hi,hx⟩:=cD y
 exact ⟨i,he.symm ▸ hi,fun x ha=> ho i _ _ (hx _ ha)⟩
abbrev iV (I:Type*) [Fintype I] (M:ℕ):=
 {w:I→ Fin (M+1)//∑ i,(w i:ℕ)≤ M}
def cA (x:iV I M) (i:I):=(x.val i).val
lemma lI {w:I→ℕ} (hw:∑ i,w i≤ M):
  ∃ x:iV I M,cA x=w:=by
 let x (i):Fin (M+1):=⟨w i,Nat.lt_succ_of_le
  ((Finset.single_le_sum (f:=w) (fun _ _=> Nat.zero_le _) (Finset.mem_univ i)).trans hw)⟩
 exact ⟨⟨x,hw⟩,rfl⟩
lemma qJ [Nonempty I] (M:ℕ) (c:(I→ℕ)→ I):
  ∃ b:I→ℕ,M<(∑i,b i)+Fintype.card I∧
   ∀ i,0< b i→∃ w,c w=i∧∀ j,b j≤ w j∧w j≤ b j+Fintype.card I:=by
 obtain ⟨x₀,_⟩:=lI (M:=M) (w:=fun _:I=>0) (by simp)
 have:Nonempty (iV I M):=⟨x₀⟩
 obtain ⟨A,ha,hd⟩:=p1 (cA (I:=I) (M:=M)) (fun x=> c (cA x))
 choose f hf bC using fun i=> A.exists_min_image (fun x=> cA x i) ha
 let C:=A.image fun x=> c (cA x)
 let b (i):=if i∈ C then cA (f i) i else 0
 have hb (x) (hx:x∈ A) (i):b i≤ cA x i:=by
  unfold b
  split
  ·exact bC i x hx
  exact Nat.zero_le _
 have hl:M<(∑i,b i)+Fintype.card I:=by
  by_contra! h
  obtain ⟨y,hy⟩:=lI (M:=M) (w:=fun i=> b i+1)
   (by simpa [Finset.sum_add_distrib] using h)
  obtain ⟨i,hi,hi'⟩:=hd y
  have hg:=hi' _ (hf i)
  change i∈ C at hi
  rw [hy] at hg
  simp [b,hi] at hg
 refine ⟨b,hl,fun i hi=>?_⟩
 have be:i∈ C:=by by_contra h; simp [b,h] at hi
 obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp be
 refine ⟨cA x,rfl,fun j=>⟨hb x hx j,?_⟩⟩
 have he:(∑i,(cA x i - b i))+(∑i,b i)=∑ i,cA x i:=by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _=> Nat.sub_add_cancel (hb x hx i)
 have hj:=Finset.single_le_sum (f:=fun i=> cA x i - b i)
  (fun _ _=> Nat.zero_le _) (Finset.mem_univ j)
 have hh:∑ i,cA x i≤ M:=x.property
 omega
end Ks.aD
namespace Ks.aD
variable {I X:Type*} [Fintype I] [Fintype X] {K M n k g:ℕ}
structure Cut (b:I→ℕ) (g:ℕ) (T:Finset I):Prop where
 some:T.Nonempty
 other:∃ i,i∉T
 sep:∀ i∈ T,∀ j∉T,b j+g< b i
lemma ya (b:I→ℕ) (g:ℕ) {z:I} (hz:b z=0)
  (hs:Fintype.card I*((Fintype.card I+1)*(g+1))<∑ i,b i):
  ∃ T,Cut b g T:=by
 let f (i):=b i/(g+1)
 let k:=Fintype.card I
 obtain ⟨a,ha,hf⟩:=Finset.exists_mem_notMem_of_card_lt_card
  (show (Finset.univ.image f).card<(Finset.range (k+1)).card by
   rw [Finset.card_range]; exact Finset.card_image_le.trans_lt (by simp [k]))
 have hne (i):f i≠a:=fun e=> hf (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e⟩)
 refine ⟨Finset.univ.filter (fun i=> a< f i),?_,⟨z,by simp [f,hz]⟩,?_⟩
 ·by_contra h
  have hb (i:I) (_:i∈ Finset.univ):b i≤(k+1)*(g+1):=by
   have hl:f i≤ a:=le_of_not_gt fun hi=>
    h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
   exact ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mp
    (show b i/(g+1)< k+1 from hl.trans_lt (Finset.mem_range.mp ha))).le
  exact hs.not_ge (by simpa [k] using Finset.sum_le_sum hb)
 intro i hi j hj
 have h₁:=(Nat.le_div_iff_mul_le (Nat.succ_pos g)).mp
  (show a+1≤ b i/(g+1) from (Finset.mem_filter.mp hi).2)
 have hj':f j< a:=lt_of_le_of_ne (le_of_not_gt (fun h=>
  hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))) (hne j)
 have h₂:=(Nat.div_lt_iff_lt_mul (Nat.succ_pos g)).mp hj'
 rw [add_mul,one_mul] at h₁
 omega
lemma o1 [Nonempty I] (aj:(I→ℕ)→ I→ℝ) (target:I→ℝ)
  (g:ℕ) (e:ℝ)
  (j7:∀ b,∃ i,aj b i≤ target i)
  (ts:∀ b w:I→ℕ,(∀j,b j≤ w j∧w j≤ b j+Fintype.card I)→
   ∀ i,aj b i≤ aj w i+e)
  (fn:∀ b T,Cut b g T→∃ i∈ T,target i+e< aj b i):
  ∃ b,∀ i,aj b i≤ target i+e:=by
 choose c hc using j7
 let k:=Fintype.card I
 obtain ⟨b,hs,hb⟩:=qJ (k*((k+1)*(g+1))+k) c
 have h (i) (hi:0< b i):aj b i≤ target i+e:=by
  obtain ⟨w,rfl,hw⟩:=hb i hi
  exact (ts b w hw _).trans (add_le_add_left (hc _) _)
 refine ⟨b,fun i=>?_⟩
 rcases Nat.eq_zero_or_pos (b i) with he | he
 ·obtain ⟨T,hT⟩:=ya b g he (Nat.lt_of_add_lt_add_right hs)
  obtain ⟨j,hj,hh⟩:=fn b T hT
  obtain ⟨z,hz⟩:=hT.other
  exact False.elim (hh.not_ge (h j (lt_of_le_of_lt (Nat.zero_le _) (hT.sep j hj z hz))))
 exact h i he
end Ks.aD
namespace Ks.aD
variable {I X:Type*} [Fintype I] [Fintype X] {K M n k g:ℕ}
def bM (b:I→ℕ) (x:X) (i:I):=
 b i+(Fintype.card I+1)*(Fintype.equivFin X x).val*(Fintype.equivFin I i).val
def kM (X I:Type*) [Fintype X] [Fintype I]:=
 (Fintype.card I+1)*Fintype.card X*Fintype.card I
lemma Cut.wB {b:I→ℕ} {T:Finset I}
  (h:Cut b (kM X I) T) (x:X) {i j:I} (hi:i∈ T) (hj:j∉T):
  bM b x j< bM b x i:=by
 have he:=Nat.mul_le_mul
  (Nat.mul_le_mul_left (Fintype.card I+1) (Fintype.equivFin X x).isLt.le)
  (Fintype.equivFin I j).isLt.le
 exact (Nat.add_le_add_left he _).trans_lt ((h.sep i hi j hj).trans_le (Nat.le_add_right _ _))
def i8 (X:Type*) [Fintype X] (b w:I→ℕ) (p:I×I):=
 Finset.univ.filter fun x:X=> p.1≠p.2∧
  bM b x p.2≤ bM b x p.1∧bM w x p.1≤ bM w x p.2
lemma oj {a b c e u v:ℕ} (h:a< b) (hl:c≠e)
  (h₁:v+(k+1)*a*e≤ u+(k+1)*a*c)
  (h₂:u+(k+1)*a*c≤ v+(k+1)*a*e+k)
  (h₃:v+(k+1)*b*e≤ u+(k+1)*b*c)
  (h₄:u+(k+1)*b*c≤ v+(k+1)*b*e+k):False:=by
 rcases lt_or_gt_of_ne hl with hc|hc
 ·have hh:(k+1)*a*e+(k+1)*b*c+(k+1)≤(k+1)*a*c+(k+1)*b*e:=by
   have hm:=Nat.mul_le_mul_left (k+1) (Nat.mul_le_mul_left (b-(a+1)) hc.le)
   have hn:=Nat.mul_le_mul_left (k+1) (show _+1≤_ from hc)
   rw [show b=a+1+(b-(a+1)) by omega]
   generalize b-(a+1)=m at*
   linarith only [hm,hn]
  omega
 have hh:(k+1)*a*c+(k+1)*b*e+(k+1)≤(k+1)*a*e+(k+1)*b*c:=by
  have hm:=Nat.mul_le_mul_left (k+1) (Nat.mul_le_mul_left (b-(a+1)) hc.le)
  have hn:=Nat.mul_le_mul_left (k+1) (show _+1≤_ from hc)
  rw [show b=a+1+(b-(a+1)) by omega]
  generalize b-(a+1)=m at*
  linarith only [hm,hn]
 omega
lemma pO (X:Type*) [Fintype X] {b w:I→ℕ}
  (hw:∀ j,b j≤ w j∧w j≤ b j+Fintype.card I) (p:I×I):
  (i8 X b w p).card≤1:=by
 have h (x) (hx:x∈ i8 X b w p):
   bM b x p.2≤ bM b x p.1∧bM b x p.1≤ bM b x p.2+Fintype.card I:=by
  obtain ⟨_,_,h₁,h₂⟩:=Finset.mem_filter.mp hx
  refine ⟨h₁,?_⟩
  unfold bM at*
  have:=hw p.1
  have:=hw p.2
  omega
 refine Finset.card_le_one.mpr fun x hx y hy=>?_
 have hp:(Fintype.equivFin I p.1).val≠(Fintype.equivFin I p.2).val:=
  fun e=>(Finset.mem_filter.mp hx).2.1 ((Fintype.equivFin I).injective (Fin.ext e))
 apply (Fintype.equivFin X).injective
 apply Fin.ext
 rcases lt_trichotomy (Fintype.equivFin X x).val (Fintype.equivFin X y).val with hl|hl|hl
 ·exact False.elim (oj hl hp (h _ hx).1 (h _ hx).2 (h _ hy).1 (h _ hy).2)
 ·exact hl
 exact False.elim (oj hl hp (h _ hy).1 (h _ hy).2 (h _ hx).1 (h _ hx).2)
lemma xo (X:Type*) [Fintype X] {b w:I→ℕ}
  (hw:∀ j,b j≤ w j∧w j≤ b j+Fintype.card I):
  ∃ S:Finset X,S.card≤(Fintype.card I)^2∧
   ∀ x∉S,∀ i j,bM b x j≤ bM b x i→ bM w x i≤ bM w x j→ i=j:=by
 refine ⟨Finset.univ.biUnion (i8 X b w),?_,fun x hx i j h h'=>?_⟩
 ·apply Finset.card_biUnion_le.trans
  exact (Finset.sum_le_sum fun p _=> pO X hw p).trans
   (by simp [Fintype.card_prod,sq])
 by_contra e
 exact hx (Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_univ _,
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,h,h'⟩⟩)
end Ks.aD
namespace Ks
def ae {W:Type*} (G:SimpleGraph W) [DecidableRel G.Adj] (x:W) (S:Finset W):=
 (S.filter fun y=>¬ G.Adj x y).card
def aq {W:Type*} (G:SimpleGraph W) [DecidableRel G.Adj] (x:W) (S:Finset W):=
 (S.filter (G.Adj x)).card
def aM {W:Type*} (G:SimpleGraph W) (U S:Finset W):=
 S.filter fun y=>∀ x∈ U,G.Adj y x
variable {W:Type*} {G:SimpleGraph W} [DecidableRel G.Adj]
 {x y:W} {A B U S T:Finset W} {m k:ℕ}
lemma bj (G:SimpleGraph W) [DecidableRel G.Adj] (x:W) (S:Finset W):
  aq G x S+ae G x S=S.card:=
 Finset.card_filter_add_card_filter_not (G.Adj x)
lemma cL (G:SimpleGraph W) [DecidableRel G.Adj] (x:W) (h:S⊆T):
  ae G x S≤ ae G x T:=
 Finset.card_le_card (Finset.filter_subset_filter _ h)
lemma j2 (G:SimpleGraph W) [DecidableRel G.Adj] (x:W) (h:S⊆T):
  aq G x S≤ aq G x T:=
 Finset.card_le_card (Finset.filter_subset_filter _ h)
lemma eU (G:SimpleGraph W) [DecidableRel G.Adj] (x:W) (h:Disjoint S T):
  ae G x S+ae G x T=ae G x (S∪T):=by
 unfold ae
 rw [Finset.filter_union,Finset.card_union_of_disjoint
  (h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
lemma vM (G:SimpleGraph W) [DecidableRel G.Adj] (S T:Finset W):
  ∑ x∈ S,ae G x T=∑ y∈ T,ae G y S:=by
 simp only [ae,Finset.card_filter]
 rw [Finset.sum_comm]
 exact Finset.sum_congr rfl fun y _=> Finset.sum_congr rfl fun x _=> by
  simp only [SimpleGraph.adj_comm]
lemma vL (G:SimpleGraph W) [DecidableRel G.Adj]
  (hl:∀ x∈ S,k≤ ae G x T) (hu:∀ y∈ T,ae G y S≤ m):
  S.card*k≤ T.card*m:=by
 have hh:=(Finset.sum_le_sum hl).trans ((vM G S T).le.trans (Finset.sum_le_sum hu))
 simpa only [Finset.sum_const,smul_eq_mul] using hh
lemma vP [Fintype W] (G:SimpleGraph W) [DecidableRel G.Adj] (x:W):
  G.degree x+ae G x Finset.univ=Fintype.card W:=by
 have h:=bj G x Finset.univ
 have he:Finset.univ.filter (G.Adj x)=G.neighborFinset x:=by ext; simp
 rwa [aq,he,SimpleGraph.card_neighborFinset_eq_degree,Finset.card_univ] at h
omit [DecidableRel G.Adj] in
lemma aT:y∈ aM G U S↔y∈ S∧∀ x∈ U,G.Adj y x:=
 Finset.mem_filter
lemma i5 (G:SimpleGraph W) [DecidableRel G.Adj] (U S:Finset W):
  S.card≤(aM G U S).card+∑ x∈ U,ae G x S:=by
 let M (x:W):=S.filter fun y=>¬ G.Adj x y
 have hs:S⊆aM G U S∪U.biUnion M:=by
  intro y hy
  by_cases he:∀ x∈ U,G.Adj y x
  ·exact Finset.mem_union_left _ (aT.mpr ⟨hy,he⟩)
  push Not at he
  obtain ⟨x,hx,hn⟩:=he
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
   ⟨x,hx,Finset.mem_filter.mpr ⟨hy,fun h=> hn h.symm⟩⟩)
 exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
  (Nat.add_le_add_left Finset.card_biUnion_le _))
lemma cz (G:SimpleGraph W) [DecidableRel G.Adj]
  (hm:∀ x∈ U,ae G x S≤ m):
  S.card≤(aM G U S).card+U.card*m:=by
 apply (i5 G U S).trans
 exact Nat.add_le_add_left (by simpa only [Finset.sum_const,smul_eq_mul] using Finset.sum_le_sum hm) _
end Ks
namespace Ks.aD
def br {V:Type} (G:SimpleGraph V) (X:Finset V) (r:V→ℕ) (x:V):=
 X.filter fun y=> G.Adj x y∧r y< r x
def fg {V I:Type} (G:SimpleGraph V) (X:Finset V) (r:V→ℕ)
  (L:V→ Finset I) (m:ℕ) (T:Finset I):=
 X.filter fun x=>(br G X r x).card*m<(T∩L x).card
def ci {V I:Type} (G:SimpleGraph V) (R:SimpleGraph I) (X:Finset V)
  (r:V→ℕ) (L:V→ Finset I) (f:V→ I) (x:V):=
 aM R ((br G X r x).image f) (L x)
structure de {V I:Type} (G:SimpleGraph V) (R:SimpleGraph I)
  (X:Finset V) (r:V→ℕ) (L:V→ Finset I) (m h:ℕ):Prop where
 levels:∀ x∈ X,r x< h
 proper:∀ x∈ X,∀ y∈ X,G.Adj x y→ r x≠r y
 aP:∀ x∈ X,(br G X r x).card*m<(L x).card
 cc:∀ i S,ae R i S≤ m
def eY {V I:Type} [Fintype V] [Fintype I] (G:SimpleGraph V) (R:SimpleGraph I)
  (X:Finset V) (r:V→ℕ) (L:V→ Finset I) (b:I→ℕ) (f:V→ I) (x:V):Prop:=
 f x∈ ci G R X r L f x∧∀ j∈ ci G R X r L f x,bM b x j≤ bM b x (f x)
variable {V I:Type} [Fintype V] [Fintype I]
 {G:SimpleGraph V} {R:SimpleGraph I} {X S:Finset V} {T:Finset I}
 {L:V→ Finset I} {r:V→ℕ} {f f':V→ I} {b w:I→ℕ}
 {i j:I} {x y:V} {m d h:ℕ}
omit [Fintype V] [Fintype I] in
lemma vI:i∈ ci G R X r L f x↔
  i∈ L x∧∀ y∈ X,G.Adj x y→ r y< r x→ R.Adj i (f y):=by
 rw [ci,aT]
 simp [br]
 grind
omit [Fintype V] [Fintype I] in
lemma nX (he:∀ y∈ br G X r x,f y=f' y):
  ci G R X r L f x=ci G R X r L f' x:=by
 rw [ci,ci,Finset.image_congr he]
omit [Fintype V] [Fintype I] in
lemma de.gM (a:de G R X r L m h) (f:V→ I) (x:V)
  (ht:(br G X r x).card*m<(T∩L x).card):
  ∃ i∈ T,i∈ ci G R X r L f x:=by
 have hh:=cz R (U:=(br G X r x).image f) (S:=T∩L x)
  (m:=m) (fun i _=> a.cc i _)
 have hc:=Nat.mul_le_mul_right m (Finset.card_image_le (s:=br G X r x) (f:=f))
 obtain ⟨i,hi⟩:=Finset.card_pos.mp (show
  0<(aM R ((br G X r x).image f) (T∩L x)).card by omega)
 obtain ⟨hi,he⟩:=aT.mp hi
 exact ⟨i,(Finset.mem_inter.mp hi).1,aT.mpr ⟨(Finset.mem_inter.mp hi).2,he⟩⟩
lemma de.wa [Nonempty I] (a:de G R X r L m h) (b:I→ℕ):
  ∃ f,∀ x∈ X,eY G R X r L b f x:=by
 suffices∀S⊆X,(∀x∈ S,br G X r x⊆S)→
   ∃ f,∀ x∈ S,eY G R X r L b f x from
  this X (Finset.Subset.refl _) (fun _ _=> Finset.filter_subset _ _)
 intro S
 induction S using Finset.strongInductionOn with
 | _ S ih=>
  intro hs hd
  rcases S.eq_empty_or_nonempty with rfl|hn
  ·exact ⟨fun _=> Classical.arbitrary I,by simp⟩
  obtain ⟨x,hx,hr⟩:=S.exists_max_image r hn
  have he (y) (hy:y∈ S):br G X r y⊆S.erase x:=by
   intro z hz
   exact Finset.mem_erase.mpr ⟨fun e=>
    (hr y hy).not_gt (e ▸ (Finset.mem_filter.mp hz).2.2),hd _ hy hz⟩
  obtain ⟨f,hf⟩:=ih _ (Finset.erase_ssubset hx) ((Finset.erase_subset _ _).trans hs)
   (fun y hy=> he _ (Finset.mem_of_mem_erase hy))
  have ho:(ci G R X r L f x).Nonempty:=by
   obtain ⟨i,_,hi⟩:=a.gM f x (T:=Finset.univ) (by simpa using a.aP x (hs hx))
   exact ⟨i,hi⟩
  obtain ⟨i,hi,hb⟩:=Finset.exists_max_image _ (bM b x) ho
  let g:=Function.update f x i
  have hg (y) (hy:y∈ S.erase x):g y=f y:=
   Function.update_of_ne (Finset.mem_erase.mp hy).1 _ _
  refine ⟨g,fun y hy=>?_⟩
  rw [eY,nX (fun z hz=> hg z (he y hy hz))]
  by_cases e:y=x
  ·rw [e,show g x=i by simp [g]]
   exact ⟨hi,hb⟩
  have hy':=Finset.mem_erase.mpr ⟨e,hy⟩
  rw [hg _ hy']
  exact hf y hy'
end Ks.aD
namespace Ks.aD
variable {V I:Type} [Fintype V] [Fintype I]
 {G:SimpleGraph V} {R:SimpleGraph I} {X S:Finset V} {T:Finset I}
 {L:V→ Finset I} {r:V→ℕ} {f f':V→ I} {b w:I→ℕ}
 {i j:I} {x y:V} {m d h:ℕ}
omit [Fintype V] [Fintype I] in
lemma go:y∈ br G X r x↔y∈ X∧G.Adj x y∧r y< r x:=
 Finset.mem_filter
def cv (k d h:ℕ):=k^2*(d+1)^h
def aA {V I:Type} (X:Finset V) (f:V→ I) (T:Finset I):=
 (X.filter fun x=> f x∈ T).card
lemma de.xI [DecidableRel G.Adj] (a:de G R X r L m h)
  (hd:G.maxDegree≤ d) (hw:∀ j,b j≤ w j∧w j≤ b j+Fintype.card I)
  (hf:∀ x∈ X,eY G R X r L b f x) (hf':∀ x∈ X,eY G R X r L w f' x):
  ∃ S:Finset V,S.card≤ cv (Fintype.card I) d h∧
   ∀ x∈ X,x∉S→ f x=f' x:=by
 obtain ⟨B,hB,hs⟩:=xo V hw
 have stable (k:ℕ):∃ S:Finset V,S.card≤ cv (Fintype.card I) d k∧
   B⊆S∧∀ x∈ X,r x< k→ x∉S→ f x=f' x:=by
  induction k with
  | zero=> exact ⟨B,by simpa [cv] using hB,Finset.Subset.refl _,by simp⟩
  | succ k ih=>
   obtain ⟨S,hS,ai,hh⟩:=ih
   let U:=S∪S.biUnion fun y=> G.neighborFinset y
   have hs':S⊆U:=Finset.subset_union_left
   refine ⟨U,?_,ai.trans hs',fun x hx hr hxu=>?_⟩
   ·have hc:=Finset.card_biUnion_le.trans (Finset.sum_le_sum
     (s:=S) fun y _=> show (G.neighborFinset y).card≤ d from
      (G.degree_le_maxDegree _).trans hd)
    rw [Finset.sum_const,smul_eq_mul] at hc
    have gd:=Nat.mul_le_mul_right (d+1) hS
    rw [cv,mul_assoc,← pow_succ,mul_add,mul_one] at gd
    unfold cv
    exact (Finset.card_union_le _ _).trans (by omega)
   have he:ci G R X r L f x=ci G R X r L f' x:=by
    apply nX
    intro y hy
    obtain ⟨hy,hxy,hr'⟩:=go.mp hy
    exact hh _ hy (by omega) fun hys=> hxu (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
     ⟨y,hys,(G.mem_neighborFinset _ _).mpr hxy.symm⟩))
   obtain ⟨h₁,h₂⟩:=hf x hx
   obtain ⟨h₃,h₄⟩:=hf' x hx
   exact hs x (fun e=> hxu (hs' (ai e))) _ _ (h₂ _ (he.symm ▸ h₃)) (h₄ _ (he ▸ h₁))
 obtain ⟨S,hS,_,hs⟩:=stable h
 exact ⟨S,hS,fun x hx=> hs x hx (a.levels x hx)⟩
omit [Fintype V] [Fintype I] in
lemma wx (hf:∀ x∈ X,x∉S→ f x=f' x) (T:Finset I):
  aA X f T≤ aA X f' T+S.card:=by
 unfold aA
 apply le_trans _ (Finset.card_union_le _ S)
 refine Finset.card_le_card (fun x hx=>?_)
 obtain ⟨hx,he⟩:=Finset.mem_filter.mp hx
 by_cases h:x∈ S
 ·exact Finset.mem_union_right _ h
 exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,hf x hx h ▸ he⟩)
lemma de.wC (a:de G R X r L m h) (hc:Cut b (kM V I) T)
  (hf:∀ x∈ X,eY G R X r L b f x):
  (fg G X r L m T).card≤ aA X f T:=by
 apply Finset.card_le_card
 intro x hx
 obtain ⟨hx,ht⟩:=Finset.mem_filter.mp hx
 obtain ⟨i,hi,he⟩:=a.gM f x ht
 exact Finset.mem_filter.mpr ⟨hx,Classical.byContradiction fun hn=>
  (hc.wB x hi hn).not_ge ((hf x hx).2 i he)⟩
end Ks.aD
namespace Ks.aD
variable {V I:Type} [Fintype V] [Fintype I]
 {G:SimpleGraph V} {R:SimpleGraph I} {X S:Finset V} {T:Finset I}
 {L:V→ Finset I} {r:V→ℕ} {f f':V→ I} {b w:I→ℕ}
 {i j:I} {x y:V} {m d h:ℕ}
omit [Fintype V] [Fintype I] in
lemma kP (X:Finset V) (f:V→ I) (T:Finset I):
  ∑ i∈ T,(aA X f {i}:ℝ)=aA X f T:=by
 rw [← Nat.cast_sum]
 unfold aA
 have h (i:I):(X.filter fun x=> f x∈({i}:Finset I))=X.filter fun x=> f x=i:=by
  ext; simp
 simp only [h,Finset.sum_card_fiberwise_eq_card_filter X T f]
omit [Fintype V] in
lemma kx (X:Finset V) (f:V→ I):
  ∑ i,(aA X f {i}:ℝ)=X.card:=by
 rw [kP]
 simp [aA]
lemma o2 [Nonempty I] [DecidableRel G.Adj] (a:de G R X r L m h)
  (hd:G.maxDegree≤ d) (target:I→ℝ) (ht:(X.card:ℝ)≤∑ i,target i)
  (hc:∀ T:Finset I,T.Nonempty→(∃j,j∉T)→
   ∑ i∈ T,(target i+cv (Fintype.card I) d h)<
    ((fg G X r L m T).card:ℝ)):
  ∃ f:V→ I,(∀x∈ X,f x∈ L x)∧
   (∀x∈ X,∀ y∈ X,G.Adj x y→ R.Adj (f x) (f y))∧
   ∀ i,(aA X f {i}:ℝ)≤ target i+cv (Fintype.card I) d h:=by
 choose φ hφ using a.wa
 let aj (b:I→ℕ) (i:I):=(aA X (φ b) {i}:ℝ)
 have hl (b):∃ i,aj b i≤ target i:=by
  obtain ⟨i,_,hi⟩:=Finset.exists_le_of_sum_le Finset.univ_nonempty
   ((kx X (φ b)).le.trans ht)
  exact ⟨i,hi⟩
 obtain ⟨b,hb⟩:=o1 aj target (kM V I) (cv (Fintype.card I) d h)
  hl (fun b w hw i=> by
   obtain ⟨S,hs,h⟩:=a.xI hd hw (hφ b) (hφ w)
   unfold aj
   exact_mod_cast ((wx h {i}).trans (Nat.add_le_add_left hs _)) )
  (fun b T hT=> by
   apply Finset.exists_lt_of_sum_lt
   unfold aj
   rw [kP]
   exact (hc T hT.some hT.other).trans_le (Nat.cast_le.mpr (a.wC hT (hφ b))))
 have be (x) (hx:x∈ X):=vI.mp (hφ b x hx).1
 refine ⟨φ b,fun x hx=>(be x hx).1,?_,hb⟩
 intro x hx y hy e
 rcases lt_or_gt_of_ne (a.proper _ hx _ hy e) with hxy|hyx
 ·exact ((be _ hy).2 _ hx e.symm hxy).symm
 exact (be _ hx).2 _ hy e hyx
end Ks.aD

-- Equitable colour classes by the Hajnal–Szemerédi theorem.
namespace Ks.Equitable
open SimpleGraph
open scoped Finset Nat
section Fiber
variable {V W α β:Type*} {G G₁ G₂:SimpleGraph V} {H:SimpleGraph W}
def aR [Fintype V] [DecidableEq α] (c:G.Coloring α) (i:α):Finset V:=
 Finset.univ.filter (fun v ↦ c v=i)
lemma qt [Fintype V] [DecidableEq α] (c:G.Coloring α) (i:α):
  aR c i=Finset.univ.filter (fun v ↦ c v=i):=rfl
@[simp]
lemma cI [Fintype V] [DecidableEq α] (c:G.Coloring α) (i:α) (v:V):
  v∈ aR c i↔c v=i:=by simp [qt]
@[simp]
lemma pB [Fintype V] [DecidableEq α] (c:G.Coloring α) (i:α):
  (aR c i:Set V)=c.colorClass i:=by ext v; simp [Coloring.colorClass]
lemma kj [Fintype V] [DecidableEq α] (c:G.Coloring α) (i:α):
  G.IsIndepSet (aR c i:Set V):=by rw [pB]; exact c.isIndepSet_colorClass i
lemma gR [Fintype V] [DecidableEq α] (c:G.Coloring α) {i j:α}
  (hij:i≠j):Disjoint (aR c i) (aR c j):=
 Finset.disjoint_left.mpr fun _ hvi hvj ↦
  hij ((cI c i _).mp hvi |>.symm.trans ((cI c j _).mp hvj))
lemma wn [Fintype V] [DecidableEq α] (c:G.Coloring α):
  (Set.univ:Set α).PairwiseDisjoint (aR c):=fun _ _ _ _ hij ↦ gR c hij
@[simp]
lemma o5 [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
  (c:G.Coloring α):Finset.univ.biUnion (aR c)=Finset.univ:=by ext v; simp
@[simp]
lemma xM [Fintype V] [Fintype α] [DecidableEq α] (c:G.Coloring α):
  ∑ i:α,#(aR c i)=Fintype.card V:=by
 classical
 rw [← Finset.card_biUnion ((wn c).subset (Set.subset_univ _)),
  o5 c,Finset.card_univ]
end Fiber
section KiersteadKostochka
universe u
variable {V:Type u} {G:SimpleGraph V} {r s:ℕ} {P P₁ P₂:Fin r→ Finset V}
lemma pl [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  (y:V) (X:Finset V):#(G.neighborFinset y∩X)=∑ x∈ X,if G.Adj y x then 1 else 0:=by
 rw [← Finset.card_filter]; congr 1; ext x; simp [mem_neighborFinset,and_comm]
lemma kO [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  (X Y:Finset V):∑ y∈ Y,#(G.neighborFinset y∩X)=∑ x∈ X,#(G.neighborFinset x∩Y):=by
 simp_rw [pl]; rw [Finset.sum_comm]
 exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp only [adj_comm]
abbrev cm (G:SimpleGraph V) [Fintype V] (r s:ℕ):Prop:=
 ¬∃c:G.Coloring (Fin r),∀ i:Fin r,#(aR c i)=s
lemma pF [Fintype V] {Q:Fin r→ Finset V}
  (tD:(Set.univ:Set (Fin r)).PairwiseDisjoint Q) (ga:∀ v:V,∃ i:Fin r,v∈ Q i)
  (tU:∀ i:Fin r,G.IsIndepSet (Q i:Set V)) (bv:∀ i:Fin r,#(Q i)=s):
  ∃ c:G.Coloring (Fin r),∀ i:Fin r,#(aR c i)=s:=by
 classical
 let col:V→ Fin r:=fun v ↦ Classical.choose (ga v)
 have be:∀ v:V,v∈ Q (col v):=fun v ↦ Classical.choose_spec (ga v)
 let c:G.Coloring (Fin r):=Coloring.mk col fun {u v} ay hEq ↦
  tU (col u) (be u) (hEq ▸ be v) ay.ne ay
 refine ⟨c,fun i ↦ ?_⟩
 have j0:aR c i=Q i:=by
  ext v; simp only [cI]; refine ⟨fun hv ↦ hv ▸ be v,fun hvi ↦ ?_⟩
  by_contra hne; exact Finset.disjoint_left.mp (tD trivial trivial hne) (be v) hvi
 rw [j0,bv i]
lemma kk [DecidableEq V] {S:Finset V} {x:V}
  (hS:G.IsIndepSet (S:Set V)) (hx:∀ z∈ S,¬ G.Adj x z):
  G.IsIndepSet (insert x S:Finset V):=fun a ha b hb hab ay ↦ by
 rcases Finset.mem_insert.mp ha with rfl | ha'<;> rcases Finset.mem_insert.mp hb with rfl | hb'
 exacts [hab rfl,hx b hb' ay,hx a ha' ay.symm,hS ha' hb' hab ay]
structure aZ (G:SimpleGraph V) {r:ℕ} (s:ℕ)
  (P:Fin r→ Finset V) (i₀:Fin r) (x₀:V):Prop where
 notMem:∀ i:Fin r,x₀∉P i
 pairwiseDisjoint:(Set.univ:Set (Fin r)).PairwiseDisjoint P
 bh:∀ v:V,v≠x₀→∃ i:Fin r,v∈ P i
 isIndepSet:∀ i:Fin r,G.IsIndepSet (P i:Set V)
 card_target:#(P i₀)=s - 1
 card_other:∀ i:Fin r,i≠i₀→#(P i)=s
lemma lB [Fintype V] (hs:1≤ s) (hno:cm G r s)
  {u:Fin r} {x₀:V} (ag:aZ G s P u x₀)
  (hx₀:∀ z∈ P u,¬ G.Adj x₀ z):False:=by
 classical
 let Q:Fin r→ Finset V:=fun i ↦ if i=u then insert x₀ (P u) else P i
 refine hno (pF (Q:=Q) ?_ ?_ ?_ ?_)
 ·intro i _ j _ hij; refine Finset.disjoint_left.mpr fun v hvi hvj ↦ ?_
  have be:∀ k,v∈ Q k→(v=x₀∧k=u)∨v∈ P k:=fun k hvk ↦ by
   dsimp only [Q] at hvk; split_ifs at hvk with hku
   exacts [(Finset.mem_insert.mp hvk).elim (fun h ↦ Or.inl ⟨h,hku⟩)
    (fun h ↦ Or.inr (hku ▸ h)),Or.inr hvk]
  rcases be i hvi with ⟨rfl,rfl⟩ | np<;> rcases be j hvj with ⟨hvx,rfl⟩ | nq
  exacts [hij rfl,ag.notMem j nq,ag.notMem i (hvx ▸ np),
   Finset.disjoint_left.mp (ag.pairwiseDisjoint trivial trivial hij) np nq]
 ·intro v; by_cases hv:v=x₀
  ·exact ⟨u,by simp [Q,hv]⟩
  ·obtain ⟨i,hi⟩:=ag.bh v hv; refine ⟨i,?_⟩; dsimp only [Q]; split_ifs with hiu
   exacts [hiu ▸ Finset.mem_insert_of_mem hi,hi]
 ·intro i; dsimp only [Q]; split_ifs with hiu
  exacts [kk (ag.isIndepSet u) hx₀,ag.isIndepSet i]
 ·intro i; dsimp only [Q]; split_ifs with hiu
  ·rw [Finset.card_insert_of_notMem (ag.notMem u),ag.card_target]; omega
  ·exact ag.card_other i hiu
lemma vS [DecidableEq V] (hs:1≤ s) {u w:Fin r} {x₀ x:V}
  (ag:aZ G s P u x₀) (hwu:w≠u) (hxw:x∈ P w)
  (eP:∀ z∈ P u,¬ G.Adj x z):
  ∃ P':Fin r→ Finset V,aZ G s P' w x₀∧P' w=(P w).erase x∧
   (∀c,c≠w→ c≠u→ P' c=P c):=by
 let P':Fin r→ Finset V:=fun c ↦
  if c=w then (P w).erase x else if c=u then insert x (P u) else P c
 have ij:∀ c,x∈ P' c→ c=u:=fun c hxc ↦ by
  by_contra hnu; by_cases hcw:c=w
  ·simp only [P',hcw,↓reduceIte,Finset.mem_erase] at hxc; exact hxc.1 rfl
  ·simp only [P',hcw,hnu,↓reduceIte] at hxc
   exact Finset.disjoint_left.mp (ag.pairwiseDisjoint trivial trivial (Ne.symm hcw)) hxw hxc
 have ai:∀ c,P' c⊆insert x (P c):=fun c z hz ↦ by
  dsimp only [P'] at hz; split_ifs at hz with hcw hcu
  exacts [Finset.mem_insert_of_mem (hcw ▸ Finset.mem_of_mem_erase hz),hcu ▸ hz,
   Finset.mem_insert_of_mem hz]
 refine ⟨P',⟨?_,?_,?_,?_,?_,?_⟩,by simp [P'],fun c hcw hcu ↦ by simp [P',hcw,hcu]⟩
 ·intro c; dsimp only [P']; split_ifs with hcw hcu
  exacts [fun h ↦ ag.notMem w (Finset.mem_of_mem_erase h),
   fun h ↦ (Finset.mem_insert.mp h).elim (fun hx ↦ ag.notMem w (hx ▸ hxw)) (ag.notMem u),
   ag.notMem c]
 ·intro c₁ _ c₂ _ hne; refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
  rcases Finset.mem_insert.mp (ai c₁ hz₁) with rfl | uR
  ·exact hne ((ij c₁ hz₁).trans (ij c₂ hz₂).symm)
  ·rcases Finset.mem_insert.mp (ai c₂ hz₂) with rfl | uS
   exacts [hne ((ij c₁ hz₁).trans (ij c₂ hz₂).symm),
    Finset.disjoint_left.mp (ag.pairwiseDisjoint trivial trivial hne) uR uS]
 ·intro v hv; by_cases hvx:v=x
  ·exact ⟨u,by simp [P',hvx,hwu.symm]⟩
  ·obtain ⟨c,hc⟩:=ag.bh v hv; refine ⟨c,?_⟩; dsimp only [P']; split_ifs with hcw hcu
   exacts [Finset.mem_erase.mpr ⟨hvx,hcw ▸ hc⟩,Finset.mem_insert_of_mem (hcu ▸ hc),hc]
 ·intro c; dsimp only [P']; split_ifs with hcw hcu
  exacts [(ag.isIndepSet w).mono fun _ hz ↦ Finset.mem_of_mem_erase hz,
   kk (ag.isIndepSet u) eP,ag.isIndepSet c]
 ·simp only [P',↓reduceIte,Finset.card_erase_of_mem hxw,ag.card_other w hwu]
 ·intro c hcw; simp only [P',hcw,↓reduceIte]; split_ifs with hcu
  ·rw [Finset.card_insert_of_notMem
    (Finset.disjoint_left.mp (ag.pairwiseDisjoint trivial trivial hwu) hxw),
    ag.card_target]; omega
  ·exact ag.card_other c hcu
def fI (G:SimpleGraph V) {r:ℕ} (P:Fin r→ Finset V) (i j:Fin r):Prop:=
 i≠j∧∃ x∈ P i,∀ w∈ P j,¬ G.Adj x w
inductive a2 (G:SimpleGraph V) {r:ℕ} (P:Fin r→ Finset V)
  (S:Finset (Fin r)):Fin r→ Fin r→ List (Fin r)→ Prop
 | nil {u:Fin r} (hu:u∈ S):a2 G P S u u [u]
 | cons {u w v:Fin r} {L:List (Fin r)} (hu:u∈ S) (ay:fI G P u w)
   (hw:a2 G P S w v L):a2 G P S u v (u::L)
lemma a2.xK {S:Finset (Fin r)} {u v:Fin r} {L:List (Fin r)}
  (hw:a2 G P S u v L):u∈ L:=by cases hw<;> simp
lemma a2.kN {S:Finset (Fin r)} {u v:Fin r} {L:List (Fin r)}
  (hw:a2 G P S u v L):u∈ S:=by cases hw<;> assumption
lemma a2.qa {S:Finset (Fin r)} {u v:Fin r} {L:List (Fin r)}
  (hw:a2 G P S u v L):v∈ S:=by induction hw<;> assumption
lemma a2.fy {S:Finset (Fin r)} {u v z:Fin r} {L:List (Fin r)}
  (hw:a2 G P S u v L) (hz:z∈ L):z∈ S:=by
 induction hw with
 | nil hu=> exact List.mem_singleton.mp hz ▸ hu
 | cons ha _ _ ih=> exact (List.mem_cons.mp hz).elim (·▸ ha) ih
lemma a2.gu {S₁ S₂:Finset (Fin r)} {u v:Fin r} {L:List (Fin r)}
  (hw:a2 G P S₁ u v L) (c1:∀ z∈ L,z∈ S₂):a2 G P S₂ u v L:=by
 induction hw with
 | nil _=> exact .nil (c1 _ (List.mem_singleton_self _))
 | cons _ ay _ ih=>
  exact .cons (c1 _ List.mem_cons_self) ay (ih fun z hz ↦ c1 z (List.mem_cons_of_mem _ hz))
lemma a2.v6 {S:Finset (Fin r)} {u v:Fin r} {L:List (Fin r)}
  (hw:a2 G P₁ S u v L) (tb:∀ a∈ S,∀ b∈ S,fI G P₁ a b→ fI G P₂ a b):
  a2 G P₂ S u v L:=by
 induction hw with
 | nil hu=> exact .nil hu
 | cons hu ay c4 ih=> exact .cons hu (tb _ hu _ c4.kN ay) ih
lemma a2.iQ {S:Finset (Fin r)} {u v z:Fin r} {L:List (Fin r)}
  (hw:a2 G P S u v L) (hz:z∈ L):
  ∃ M:List (Fin r),List.Sublist M L∧a2 G P S z v M:=by
 induction hw with
 | @nil u₀ hu=> rw [List.mem_singleton] at hz; subst hz; exact ⟨[z],List.Sublist.refl _,.nil hu⟩
 | @cons a _ _ tail ha ay c4 ih=>
  rcases List.mem_cons.mp hz with rfl | be
  ·exact ⟨z::tail,List.Sublist.refl _,.cons ha ay c4⟩
  ·obtain ⟨M,ai,hM⟩:=ih be; exact ⟨M,List.sublist_cons_of_sublist a ai,hM⟩
lemma a2.xY {S:Finset (Fin r)} {u v:Fin r} {L:List (Fin r)}
  (hw:a2 G P S u v L):
  ∃ M:List (Fin r),List.Sublist M L∧M.Nodup∧a2 G P S u v M:=by
 induction hw with
 | @nil u₀ hu=> exact ⟨[u₀],List.Sublist.refl _,List.nodup_singleton u₀,.nil hu⟩
 | @cons a _ _ _ ha ay _ ih=>
  obtain ⟨M,ai,hnd,hM⟩:=ih
  exact if haM:a∈ M then let ⟨M',ib,hM'⟩:=hM.iQ haM
   ⟨M',ib.trans (List.sublist_cons_of_sublist a ai),hnd.sublist ib,hM'⟩
  else ⟨a::M,ai.cons_cons a,List.nodup_cons.mpr ⟨haM,hnd⟩,.cons ha ay hM⟩
def bp (G:SimpleGraph V) {r:ℕ} (P:Fin r→ Finset V)
  (S:Finset (Fin r)) (u v:Fin r):Prop:=
 ∃ L:List (Fin r),L.Nodup∧a2 G P S u v L
lemma bp.refl {S:Finset (Fin r)} {u:Fin r} (hu:u∈ S):
  bp G P S u u:=⟨[u],List.nodup_singleton u,.nil hu⟩
lemma bp.mono {S₁ S₂:Finset (Fin r)} (ai:S₁⊆S₂) {u v:Fin r}
  (h:bp G P S₁ u v):bp G P S₂ u v:=
 let ⟨L,hnd,hw⟩:=h; ⟨L,hnd,hw.gu fun _ hz ↦ ai (hw.fy hz)⟩
lemma bp.iP {S:Finset (Fin r)} {u w v:Fin r} (hu:u∈ S)
  (ay:fI G P u w) (hw:bp G P S w v):bp G P S u v:=
 let ⟨_,_,hL⟩:=hw; let ⟨M,_,hnd,hM⟩:=(a2.cons hu ay hL).xY; ⟨M,hnd,hM⟩
lemma og (hs:1≤ s) {S:Finset (Fin r)} {u i₀:Fin r} {x₀:V}
  {L:List (Fin r)} (hw:a2 G P S u i₀ L) (ag:aZ G s P i₀ x₀)
  (hnd:L.Nodup):∃ P':Fin r→ Finset V,
   aZ G s P' u x₀∧P' u⊆P u∧∀ c,c∉L→ P' c=P c:=by
 classical
 induction hw with
 | nil _=> exact ⟨P,ag,Finset.Subset.refl _,fun _ _ ↦ rfl⟩
 | @cons a b _ tail _ ay c4 ih=>
  obtain ⟨mP,kc⟩:=List.nodup_cons.mp hnd
  obtain ⟨P₁,jX,kb,fo⟩:=ih ag kc
  obtain ⟨hab,x,hxa,eP⟩:=ay
  obtain ⟨P',eN,qV,qW⟩:=vS hs jX hab
   (fo a mP ▸ hxa) (fun z hz ↦ eP z (kb hz))
  refine ⟨P',eN,qV ▸ fo a mP ▸ Finset.erase_subset _ _,fun c hc ↦ ?_⟩
  have mW:c∉tail:=fun h ↦ hc (List.mem_cons_of_mem a h)
  rw [qW c (fun h ↦ hc (h ▸ List.mem_cons_self))
   (fun h ↦ mW (h ▸ c4.xK)),fo c mW]
def au (G:SimpleGraph V) {r:ℕ}
  (P:Fin r→ Finset V) (i₀:Fin r):Finset (Fin r):=by
 classical exact Finset.univ.filter (fun i ↦ bp G P Finset.univ i i₀)
@[simp]
lemma cK {i₀ i:Fin r}:
  i∈ au G P i₀↔bp G P Finset.univ i i₀:=by simp [au]
def af (G:SimpleGraph V) {r:ℕ}
  (P:Fin r→ Finset V) (i₀:Fin r):Finset (Fin r):=Finset.univ \ au G P i₀
@[simp]
lemma cJ {i₀ i:Fin r}:i∈ af G P i₀↔i∉au G P i₀:=by
 simp [af]
lemma d0 (G:SimpleGraph V) (P:Fin r→ Finset V) (i₀:Fin r):
  i₀∈ au G P i₀:=cK.mpr (.refl (Finset.mem_univ i₀))
lemma em (P:Fin r→ Finset V) (i₀:Fin r):
  #(au G P i₀)+#(af G P i₀)=r:=by
 rw [af,← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
  Finset.union_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
lemma n8 {i₀ u:Fin r}:
  bp G P Finset.univ u i₀↔bp G P (au G P i₀) u i₀:=
 ⟨fun ⟨L,hnd,hw⟩ ↦ ⟨L,hnd,hw.gu fun _ hz ↦
  let ⟨M,ai,hM⟩:=hw.iQ hz; cK.mpr ⟨M,hnd.sublist ai,hM⟩⟩,
  fun h ↦ h.mono (Finset.subset_univ _)⟩
def aB [DecidableEq V] (G:SimpleGraph V) {r:ℕ}
  (P:Fin r→ Finset V) (i₀:Fin r) (x₀:V):Finset V:=
 insert x₀ ((af G P i₀).biUnion P)
@[simp]
lemma eS [DecidableEq V] {i₀:Fin r} {x₀ y:V}:
  y∈ aB G P i₀ x₀↔y=x₀∨∃ c∈ af G P i₀,y∈ P c:=by simp [aB]
lemma p0 [DecidableEq V] {i₀:Fin r} {x₀:V}
  (ag:aZ G s P i₀ x₀):
  Disjoint (aB G P i₀ x₀) ((au G P i₀).biUnion P):=by
 rw [Finset.disjoint_left]; intro y hyB hyA; obtain ⟨j,hjA,hyj⟩:=Finset.mem_biUnion.mp hyA
 rcases eS.mp hyB with rfl | ⟨c,hcB,hyc⟩
 ·exact ag.notMem j hyj
 ·exact Finset.disjoint_left.mp (ag.pairwiseDisjoint trivial trivial
   fun (h:c=j) ↦ (cJ.mp hcB) (h ▸ hjA)) hyc hyj
lemma oZ [Fintype V] [DecidableEq V] {i₀:Fin r} {x₀:V}
  (ag:aZ G s P i₀ x₀):
  aB G P i₀ x₀∪(au G P i₀).biUnion P=Finset.univ:=by
 ext v; simp only [Finset.mem_union,eS,Finset.mem_biUnion,Finset.mem_univ,iff_true]
 exact if hv:v=x₀ then Or.inl (Or.inl hv) else let ⟨c,hc⟩:=ag.bh v hv
  if hcA:c∈ au G P i₀ then Or.inr ⟨c,hcA,hc⟩
  else Or.inl (Or.inr ⟨c,cJ.mpr hcA,hc⟩)
lemma gP [DecidableEq V] {i₀:Fin r} {x₀:V}
  (ag:aZ G s P i₀ x₀):
  #(aB G P i₀ x₀)=#(af G P i₀)*s+1:=by
 have uI:x₀∉(af G P i₀).biUnion P:=by
  simp only [Finset.mem_biUnion,not_exists,not_and]; exact fun c _ ↦ ag.notMem c
 rw [aB,Finset.card_insert_of_notMem uI,
  Finset.card_biUnion (ag.pairwiseDisjoint.subset (Set.subset_univ _)),
  Finset.sum_congr rfl (fun c hc ↦ ag.card_other c
   fun h ↦ (cJ.mp hc) (h ▸ d0 G P i₀)),
  Finset.sum_const,smul_eq_mul]
lemma iB [Fintype V] [DecidableEq V]
  [DecidableRel G.Adj] (hs:1≤ s) (hno:cm G r s) {i₀ j:Fin r} {x₀ y:V}
  (ag:aZ G s P i₀ x₀) (hy:y∈ aB G P i₀ x₀) (hj:j∈ au G P i₀):
  (G.neighborFinset y∩P j).Nonempty:=by
 by_contra dY; rw [Finset.not_nonempty_iff_eq_empty] at dY
 have ia:∀ z∈ P j,¬ G.Adj y z:=fun z hz ay ↦
  Finset.notMem_empty z (dY ▸ Finset.mem_inter.mpr ⟨(mem_neighborFinset G y z).mpr ay,hz⟩)
 rcases eS.mp hy with rfl | ⟨c,hcB,hyc⟩
 ·obtain ⟨L,hnd,hw⟩:=cK.mp hj
  obtain ⟨P',eN,ib,_⟩:=og hs hw ag hnd
  exact lB hs hno eN fun z hz ↦ ia z (ib hz)
 ·exact (cJ.mp hcB) (cK.mpr (bp.iP (Finset.mem_univ c)
   ⟨fun h ↦ (cJ.mp hcB) (h ▸ hj),y,hyc,ia⟩ (cK.mp hj)))
lemma er [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  {i₀:Fin r} {x₀ v:V} (ag:aZ G s P i₀ x₀):
  #(G.neighborFinset v∩aB G P i₀ x₀)+
   #(G.neighborFinset v∩(au G P i₀).biUnion P)=G.degree v:=by
 rw [← Finset.card_union_of_disjoint ((p0 ag).mono
   Finset.inter_subset_right Finset.inter_subset_right),
  ← Finset.inter_union_distrib_left,oZ ag,
  Finset.inter_univ,card_neighborFinset_eq_degree]
lemma k8 [Fintype V] [DecidableEq V]
  [DecidableRel G.Adj] {i₀:Fin r} {x₀ v:V} (ag:aZ G s P i₀ x₀)
  (S:Finset (Fin r)):
  #(G.neighborFinset v∩S.biUnion P)=∑ j∈ S,#(G.neighborFinset v∩P j):=by
 rw [Finset.inter_biUnion,Finset.card_biUnion]
 exact fun _ _ _ _ hne ↦ (ag.pairwiseDisjoint trivial trivial hne).mono
  Finset.inter_subset_right Finset.inter_subset_right
lemma i3 [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  {i₀:Fin r} {x₀ v:V} (ag:aZ G s P i₀ x₀) {J S:Finset (Fin r)}
  (hJS:J⊆S) (hne:∀ j∈ J,(G.neighborFinset v∩P j).Nonempty):
  #J≤#(G.neighborFinset v∩S.biUnion P):=by
 calc #J=∑ _j∈ J,1:=by simp
  _≤∑ j∈ J,#(G.neighborFinset v∩P j):=
    Finset.sum_le_sum fun j hj ↦ Finset.card_pos.mpr (hne j hj)
  _=#(G.neighborFinset v∩J.biUnion P):=
    (k8 ag J).symm
  _≤#(G.neighborFinset v∩S.biUnion P):=Finset.card_le_card
    (Finset.inter_subset_inter_left (Finset.biUnion_subset_biUnion_of_subset_left P hJS))
lemma k9 [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  (hs:1≤ s) (hno:cm G r s) {i₀:Fin r} {x₀ y:V}
  (ag:aZ G s P i₀ x₀) (hy:y∈ aB G P i₀ x₀):
  #(au G P i₀)≤#(G.neighborFinset y∩(au G P i₀).biUnion P):=
 i3 ag (Finset.Subset.refl _) fun _ hj ↦
  iB hs hno ag hy hj
lemma nW [Fintype V] [DecidableRel G.Adj] (hs:1≤ s)
  (aN:∀ v,G.degree v< r) (hno:cm G r s) {i₀:Fin r} {x₀:V}
  (ag:aZ G s P i₀ x₀):
  1≤#(af G P i₀)∧#(af G P i₀)< r:=by
 classical
 have mQ:1≤#(au G P i₀):=Finset.card_pos.mpr ⟨i₀,d0 G P i₀⟩
 have hab:=em (G:=G) P i₀
 have h1:=k9 hs hno ag (eS.mpr (Or.inl rfl))
 have h2:=er ag (v:=x₀); have h3:=aN x₀; omega
abbrev ds (r:ℕ):Prop:=
 ∀ b'< r,1≤ b'→∀ (s':ℕ) {W:Type u} [Fintype W] (H:SimpleGraph W) [DecidableRel H.Adj],
  Fintype.card W=b'*s'→(∀w,H.degree w< b')→
  ∃ c:H.Coloring (Fin b'),∀ i:Fin b',#(aR c i)=s'
abbrev fM (G:SimpleGraph V) {r:ℕ} (s:ℕ)
  (P:Fin r→ Finset V) (i₀:Fin r):Prop:=
 ∀ (P':Fin r→ Finset V) (i₀':Fin r) (x₀':V),
  aZ G s P' i₀' x₀'→#(af G P i₀)≤#(af G P' i₀')
lemma wX [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (hs:1≤ s)
  (ih_r:ds.{u} r) (aN:∀ v,G.degree v< r) (hno:cm G r s)
  {i₀:Fin r} {x₀ y:V} (ag:aZ G s P i₀ x₀) (hy:y∈ aB G P i₀ x₀):
  ∃ QB:Fin r→ Finset V,((af G P i₀:Set (Fin r)).PairwiseDisjoint QB)∧
   (∀v∈(aB G P i₀ x₀).erase y,∃ c∈ af G P i₀,v∈ QB c)∧
   (∀c∈ af G P i₀,QB c⊆(aB G P i₀ x₀).erase y)∧
   (∀c∈ af G P i₀,G.IsIndepSet (QB c:Set V))∧
   (∀c∈ af G P i₀,#(QB c)=s):=by
 obtain ⟨f8,mT⟩:=nW hs aN hno ag
 set Sy:=(aB G P i₀ x₀).erase y
 have q0:Fintype.card (Sy:Set V)=#(af G P i₀)*s:=by
  rw [← Set.toFinset_card,Finset.toFinset_coe,Finset.card_erase_of_mem hy,gP ag]
  exact Nat.add_sub_cancel _ 1
 have q1:∀ u:(Sy:Set V),(G.induce (Sy:Set V)).degree u<#(af G P i₀):=
  fun u ↦ by
   have hle:(G.induce (Sy:Set V)).degree u≤#(G.neighborFinset u.1∩aB G P i₀ x₀):=by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_le_card_of_injOn Subtype.val (fun w hw ↦ Finset.mem_coe.mpr
     (Finset.mem_inter.mpr ⟨(mem_neighborFinset G u.1 w.1).mpr
      ((mem_neighborFinset (G.induce (Sy:Set V)) u w).mp hw),
      Finset.mem_of_mem_erase w.2⟩)) fun _ _ _ _ h ↦ Subtype.ext h
   have h1:=k9 hs hno ag (Finset.mem_of_mem_erase u.2)
   have h2:=er ag (v:=u.1)
   have h3:=em (G:=G) P i₀; have h4:=aN u.1; omega
 obtain ⟨cB,hcB⟩:=ih_r _ mT f8 s (G.induce (Sy:Set V)) q0 q1
 let eB:af G P i₀≃ Fin #(af G P i₀):=
  Fintype.equivFinOfCardEq (Fintype.card_coe (af G P i₀))
 let QB:Fin r→ Finset V:=fun c ↦ if hc:c∈ af G P i₀ then
  (aR cB (eB ⟨c,hc⟩)).map ⟨Subtype.val,Subtype.val_injective⟩ else ∅
 refine ⟨QB,?_,?_,?_,?_,fun c hc ↦ by simp only [QB,hc,↓reduceDIte,Finset.card_map,hcB]⟩
 ·intro c₁ hc₁ c₂ hc₂ hne; have ty:c₁∈ af G P i₀:=hc₁
  have tz:c₂∈ af G P i₀:=hc₂
  change Disjoint (QB c₁) (QB c₂); simp only [QB,ty,tz,↓reduceDIte,Finset.disjoint_map]
  exact gR cB fun h ↦ hne (congrArg Subtype.val (eB.injective h))
 ·intro v hv; obtain ⟨c,hc⟩:=eB.surjective (cB ⟨v,hv⟩)
  exact ⟨c.1,c.2,by simp only [QB,c.2,↓reduceDIte,Finset.mem_map,
   Function.Embedding.coeFn_mk]; exact ⟨⟨v,hv⟩,(cI cB _ _).mpr hc.symm,rfl⟩⟩
 ·intro c hc v hv
  simp only [QB,hc,↓reduceDIte,Finset.mem_map,Function.Embedding.coeFn_mk] at hv
  rcases hv with ⟨w,_,rfl⟩; exact w.2
 ·intro c hc a ha b' hb' hab ay
  simp only [QB,hc,↓reduceDIte,Finset.coe_map,Function.Embedding.coeFn_mk,
   Set.mem_image] at ha hb'
  rcases ha with ⟨ua,hua,rfl⟩; rcases hb' with ⟨ub,hub,rfl⟩
  exact kj cB _ hua hub (fun h ↦ hab (congrArg Subtype.val h)) ay
def a7 (G:SimpleGraph V) {r:ℕ}
  (P:Fin r→ Finset V) (i₀ i:Fin r):Finset (Fin r):=by
 classical
 exact (au G P i₀).filter fun u ↦ ¬ bp G P ((au G P i₀).erase i) u i₀
@[simp]
lemma cu {i₀ i u:Fin r}:u∈ a7 G P i₀ i↔
  u∈ au G P i₀∧¬ bp G P ((au G P i₀).erase i) u i₀:=by simp [a7]
lemma fb (P:Fin r→ Finset V) (i₀ i:Fin r):
  a7 G P i₀ i⊆au G P i₀:=fun _ hu ↦ (cu.mp hu).1
lemma lq (P:Fin r→ Finset V) (i₀:Fin r):
  a7 G P i₀ i₀=au G P i₀:=by
 ext u; simp only [cu,and_iff_left_iff_imp]
 exact fun _ ⟨_,_,hw⟩ ↦ Finset.notMem_erase i₀ _ hw.qa
lemma fx {i₀ i:Fin r} (hi:i∈ au G P i₀):
  i∈ a7 G P i₀ i:=
 cu.mpr ⟨hi,fun ⟨_,_,hw⟩ ↦ Finset.notMem_erase i _ hw.kN⟩
lemma va {i₀ i:Fin r} (hne:i≠i₀):i₀∉a7 G P i₀ i:=
 fun h ↦ (cu.mp h).2 (.refl (Finset.mem_erase.mpr ⟨hne.symm,d0 G P i₀⟩))
lemma jc {i₀ u v:Fin r} (huv:u∈ a7 G P i₀ v):
  a7 G P i₀ u⊆a7 G P i₀ v:=fun z hz ↦ by
 obtain ⟨_,kd⟩:=cu.mp huv; obtain ⟨hzA,uP⟩:=cu.mp hz
 refine cu.mpr ⟨hzA,fun ⟨L,hnd,hw⟩ ↦ ?_⟩; by_cases huL:u∈ L
 ·obtain ⟨M,ai,hM⟩:=hw.iQ huL; exact kd ⟨M,hnd.sublist ai,hM⟩
 ·exact uP ⟨L,hnd,hw.gu fun w hwL ↦ Finset.mem_erase.mpr
   ⟨fun h ↦ huL (h ▸ hwL),Finset.mem_of_mem_erase (hw.fy hwL)⟩⟩
lemma lr {i₀ u v:Fin r} (huv:u∈ a7 G P i₀ v)
  (hvu:v∈ a7 G P i₀ u):u=v:=by
 by_contra hne; obtain ⟨hvA,us⟩:=cu.mp hvu
 obtain ⟨_,kd⟩:=cu.mp huv
 obtain ⟨L,hnd,hw⟩:=n8.mp (cK.mp hvA)
 by_cases huL:u∈ L
 ·cases hw with
  | nil _=> exact hne (List.mem_singleton.mp huL)
  | @cons _ _ _ tail _ _ c4=>
   obtain ⟨ur,kc⟩:=List.nodup_cons.mp hnd
   obtain ⟨M,ai,hM⟩:=c4.iQ ((List.mem_cons.mp huL).resolve_left hne)
   exact kd ⟨M,kc.sublist ai,hM.gu fun z hzM ↦ Finset.mem_erase.mpr
    ⟨fun hzv ↦ ur (hzv ▸ ai.subset hzM),hM.fy hzM⟩⟩
 ·exact us ⟨L,hnd,hw.gu fun z hzL ↦ Finset.mem_erase.mpr
   ⟨fun hzu ↦ huL (hzu ▸ hzL),hw.fy hzL⟩⟩
lemma oU {i₀ c w j:Fin r} (hw:w∈ a7 G P i₀ c)
  (hwc:w≠c) (hjA:j∈ au G P i₀) (ay:fI G P w j):
  j∈ a7 G P i₀ c:=
 cu.mpr ⟨hjA,fun t0 ↦ (cu.mp hw).2
  (bp.iP (Finset.mem_erase.mpr ⟨hwc,(cu.mp hw).1⟩) ay t0)⟩
def dt (G:SimpleGraph V) {r:ℕ}
  (P:Fin r→ Finset V) (i₀ w:Fin r):Prop:=
 w∈ au G P i₀∧w≠i₀∧a7 G P i₀ w={w}
lemma dt.n7 {i₀ w j:Fin r}
  (aS:dt G P i₀ w) (hj:j∈(au G P i₀).erase w):
  bp G P ((au G P i₀).erase w) j i₀:=by
 by_contra hnr; have be:j∈ a7 G P i₀ w:=
  cu.mpr ⟨Finset.mem_of_mem_erase hj,hnr⟩
 rw [aS.2.2,Finset.mem_singleton] at be; exact (Finset.ne_of_mem_erase hj) be
lemma lx {i₀ c:Fin r} (hcA:c∈ au G P i₀)
  (tr:c≠i₀):∃ w∈ a7 G P i₀ c,dt G P i₀ w:=by
 obtain ⟨w,ii,uw⟩:=Finset.exists_min_image (a7 G P i₀ c)
  (fun u ↦ #(a7 G P i₀ u)) ⟨c,fx hcA⟩
 have hwA:w∈ au G P i₀:=fb P i₀ c ii
 refine ⟨w,ii,hwA,fun h ↦ va tr (h ▸ ii),Finset.Subset.antisymm
  (fun u hu ↦ ?_) (Finset.singleton_subset_iff.mpr (fx hwA))⟩
 rw [Finset.mem_singleton]; by_contra huw
 have hlt:=Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨jc hu,
  fun hEq ↦ huw (lr hu (hEq ▸ fx hwA))⟩)
 have hle:=uw u (jc ii hu); omega
def bf (G:SimpleGraph V) {r:ℕ}
  (P:Fin r→ Finset V) (i₀ w:Fin r):Finset V:=by
 classical exact (P w).filter fun x ↦∃j∈(au G P i₀).erase w,∀ z∈ P j,¬ G.Adj x z
@[simp]
lemma eT {i₀ w:Fin r} {x:V}:x∈ bf G P i₀ w↔
  x∈ P w∧∃ j∈(au G P i₀).erase w,∀ z∈ P j,¬ G.Adj x z:=by simp [bf]
def aY [DecidableEq V] (G:SimpleGraph V) {r:ℕ}
  (P:Fin r→ Finset V) (i₀ w:Fin r):Finset V:=P w \ bf G P i₀ w
@[simp]
lemma nO [DecidableEq V] {i₀ w:Fin r} {x:V}:
  x∈ aY G P i₀ w↔x∈ P w∧x∉bf G P i₀ w:=by simp [aY]
def bN [Fintype V] [DecidableEq V] (G:SimpleGraph V)
  [DecidableRel G.Adj] {r:ℕ} (P:Fin r→ Finset V) (i₀:Fin r) (x₀:V) (w:Fin r) (z:V):
  Finset V:=(aB G P i₀ x₀).filter fun y ↦ G.neighborFinset y∩P w={z}
@[simp]
lemma fA [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {i₀ w:Fin r}
  {x₀ z y:V}:
  y∈ bN G P i₀ x₀ w z↔y∈ aB G P i₀ x₀∧G.neighborFinset y∩P w={z}:=by
 simp [bN]
lemma nS {i₀ w:Fin r} (hwA:w∈ au G P i₀) (uA:w≠i₀):
  (bf G P i₀ w).Nonempty:=by
 obtain ⟨L,_,hw⟩:=n8.mp (cK.mp hwA)
 cases hw with
 | nil _=> exact (uA rfl).elim
 | @cons _ j _ _ _ ay c4=>
  obtain ⟨hwj,x,hxw,eP⟩:=ay
  exact ⟨x,eT.mpr ⟨hxw,j,Finset.mem_erase.mpr ⟨hwj.symm,c4.kN⟩,
   eP⟩⟩
lemma n9 [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  (hs:1≤ s) (ih_r:ds.{u} r) (aN:∀ v,G.degree v< r) (hno:cm G r s)
  {PA:Fin r→ Finset V} {i₀ t w:Fin r} {x₀ z u:V}
  (ag:aZ G s P i₀ x₀) (hPA:aZ G s PA t x₀)
  (jn:∀ c∈ af G P i₀,PA c=P c) (hwA:w∈ au G P i₀) (hwt:w≠t)
  (hzw:z∈ PA w) (uh:PA w⊆P w) (huS:u∈ bN G P i₀ x₀ w z):
  ∃ QB:Fin r→ Finset V,
   (∀v∈(aB G P i₀ x₀).erase u,∃ c∈ af G P i₀,v∈ QB c)∧
   aZ G s (fun c ↦ if c∈ af G P i₀ then QB c
    else if c=w then insert u ((PA w).erase z) else PA c) t z:=by
 obtain ⟨huB,uo⟩:=fA.mp huS
 obtain ⟨QB,qY,gX,lT,qZ,qX⟩:=
  wX hs ih_r aN hno ag huB
 have hwB:w∉af G P i₀:=fun h ↦ (cJ.mp h) hwA
 have eC:∀ c,c∉af G P i₀→ Disjoint (PA c) (aB G P i₀ x₀):=
  fun c jV ↦ Finset.disjoint_left.mpr fun v hvc hvB ↦ by
   rcases eS.mp hvB with rfl | ⟨d,hdB,hvd⟩
   exacts [hPA.notMem c hvc,Finset.disjoint_left.mp
    (hPA.pairwiseDisjoint trivial trivial fun (h:c=d) ↦ jV (h ▸ hdB))
    hvc (jn d hdB ▸ hvd)]
 have hzu:z≠u:=fun h ↦ Finset.disjoint_left.mp (eC w hwB) hzw (h ▸ huB)
 have lU:∀ c v,v∈(if c∈ af G P i₀ then QB c
   else if c=w then insert u ((PA w).erase z) else PA c)→
   (c∈ af G P i₀∧v∈(aB G P i₀ x₀).erase u)∨
   (c∉af G P i₀∧((v=u∧c=w)∨v∈ PA c)):=fun c v hv ↦ by
  split_ifs at hv with hcB hcw
  exacts [Or.inl ⟨hcB,lT c hcB hv⟩,Or.inr ⟨hcB,(Finset.mem_insert.mp hv).elim
   (fun h ↦ Or.inl ⟨h,hcw⟩) (fun h ↦ Or.inr (hcw ▸ Finset.mem_of_mem_erase h))⟩,
   Or.inr ⟨hcB,Or.inr hv⟩]
 refine ⟨QB,gX,?_,?_,?_,?_,?_,?_⟩
 ·intro c; split_ifs with hcB hcw
  exacts [fun hzc ↦ Finset.disjoint_left.mp (eC w hwB) hzw
    (Finset.mem_of_mem_erase (lT c hcB hzc)),
   fun h ↦ (Finset.mem_insert.mp h).elim hzu fun h' ↦ (Finset.mem_erase.mp h').1 rfl,
   fun hzc ↦ Finset.disjoint_left.mp
    (hPA.pairwiseDisjoint trivial trivial (Ne.symm hcw)) hzw hzc]
 ·intro c₁ _ c₂ _ hne; refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
  rcases lU c₁ v hv₁ with ⟨h1B,h1v⟩ | ⟨lK,h1⟩<;>
  rcases lU c₂ v hv₂ with ⟨h2B,h2v⟩ | ⟨lL,h2⟩
  ·simp only [h1B,h2B,↓reduceIte] at hv₁ hv₂
   exact Finset.disjoint_left.mp (qY h1B h2B hne) hv₁ hv₂
  ·exact h2.elim (fun ⟨hvu,_⟩ ↦ Finset.ne_of_mem_erase h1v hvu) fun ig ↦
    Finset.disjoint_left.mp (eC c₂ lL) ig (Finset.mem_of_mem_erase h1v)
  ·exact h1.elim (fun ⟨hvu,_⟩ ↦ Finset.ne_of_mem_erase h2v hvu) fun ie ↦
    Finset.disjoint_left.mp (eC c₁ lK) ie (Finset.mem_of_mem_erase h2v)
  ·rcases h1 with ⟨rfl,rfl⟩ | ie<;> rcases h2 with ⟨hvu,rfl⟩ | ig
   exacts [hne rfl,Finset.disjoint_left.mp (eC c₂ lL) ig huB,
    Finset.disjoint_left.mp (eC c₁ lK) ie (hvu ▸ huB),
    Finset.disjoint_left.mp (hPA.pairwiseDisjoint trivial trivial hne) ie ig]
 ·intro v hvz; by_cases hvu:v=u
  ·subst hvu; exact ⟨w,by simp [hwB]⟩
  ·by_cases ke:v∈ aB G P i₀ x₀
   ·obtain ⟨c,hcB,hvc⟩:=gX v (Finset.mem_erase.mpr ⟨hvu,ke⟩)
    exact ⟨c,by simp [hcB,hvc]⟩
   ·obtain ⟨c,hvc⟩:=hPA.bh v fun h ↦ ke (eS.mpr (Or.inl h))
    have jV:c∉af G P i₀:=
     fun hcB ↦ ke (eS.mpr (Or.inr ⟨c,hcB,jn c hcB ▸ hvc⟩))
    refine ⟨c,?_⟩; simp only [jV,↓reduceIte]; split_ifs with hcw
    exacts [hcw ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvz,hvc⟩),hvc]
 ·intro c; split_ifs with hcB hcw
  exacts [qZ c hcB,kk
   ((hPA.isIndepSet w).mono fun _ h ↦ Finset.mem_of_mem_erase h) fun v hv ay ↦
    Finset.ne_of_mem_erase hv (Finset.mem_singleton.mp (uo ▸ Finset.mem_inter.mpr
     ⟨(mem_neighborFinset G u v).mpr ay,uh (Finset.mem_of_mem_erase hv)⟩)),
   hPA.isIndepSet c]
 ·have htB:t∉af G P i₀:=fun htB ↦ by
   have h1:=ag.card_other t fun h ↦ (cJ.mp htB) (h ▸ d0 G P i₀)
   have h2:=hPA.card_target; rw [jn t htB] at h2; omega
  simp only [htB,hwt.symm,↓reduceIte,hPA.card_target]
 ·intro c hct; split_ifs with hcB hcw
  ·exact qX c hcB
  ·rw [Finset.card_insert_of_notMem (fun hu' ↦ Finset.disjoint_left.mp (eC w hwB)
    (Finset.mem_of_mem_erase hu') huB),Finset.card_erase_of_mem hzw,
    hPA.card_other w hwt]; omega
  ·exact hPA.card_other c hct
lemma kv [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  (hs:1≤ s) (ih_r:ds.{u} r) (aN:∀ v,G.degree v< r) (hno:cm G r s)
  {i₀ w:Fin r} {x₀ x y:V} (ag:aZ G s P i₀ x₀)
  (aS:dt G P i₀ w) (hxM:x∈ bf G P i₀ w)
  (hyS:y∈ bN G P i₀ x₀ w x):False:=by
 obtain ⟨hxw,j,h8,eP⟩:=eT.mp hxM
 obtain ⟨L,hnd,hwL⟩:=aS.n7 h8
 obtain ⟨P₁,jX,kb,fo⟩:=og hs hwL ag hnd
 have lS:P₁ w=P w:=fo w fun h ↦ Finset.notMem_erase w _ (hwL.fy h)
 obtain ⟨_,_,eN⟩:=n9 hs ih_r aN hno ag jX
  (fun c hc ↦ fo c fun hL ↦ (cJ.mp hc)
   (Finset.mem_of_mem_erase (hwL.fy hL)))
  aS.1 (Finset.ne_of_mem_erase h8).symm (lS ▸ hxw) (lS ▸ Finset.Subset.refl _) hyS
 refine lB hs hno eN fun z hz ↦ ?_
 simp only [show j∉af G P i₀ from
  fun h ↦ (cJ.mp h) (Finset.mem_of_mem_erase h8),
  Finset.ne_of_mem_erase h8,↓reduceIte] at hz
 exact eP z (kb hz)
lemma nT [Fintype V] [DecidableEq V]
  [DecidableRel G.Adj] (hs:1≤ s) (ih_r:ds.{u} r) (aN:∀ v,G.degree v< r)
  (hno:cm G r s) {i₀ w:Fin r} {x₀:V} (ag:aZ G s P i₀ x₀)
  (aS:dt G P i₀ w)
  (qS:∀ x∈ bf G P i₀ w,
   #(G.neighborFinset x∩aB G P i₀ x₀)≤2*#(af G P i₀)):False:=by
 have jl:bf G P i₀ w⊆P w:=fun _ hx ↦ (eT.mp hx).1
 have lR:#(P w)=s:=ag.card_other w aS.2.1
 have t4:#(bf G P i₀ w)≤ s:=lR ▸ Finset.card_le_card jl
 have qT:∀ z∈ aY G P i₀ w,
   #(G.neighborFinset z∩aB G P i₀ x₀)≤#(af G P i₀):=fun z hz ↦ by
  obtain ⟨hzw,uN⟩:=nO.mp hz
  have qM:=i3 (v:=z) ag (Finset.erase_subset w _)
   fun j hj ↦ by
    by_contra dY; rw [Finset.not_nonempty_iff_eq_empty] at dY
    exact uN (eT.mpr ⟨hzw,j,hj,fun u hu ay ↦
     Finset.notMem_empty u (dY ▸ Finset.mem_inter.mpr
      ⟨(mem_neighborFinset G z u).mpr ay,hu⟩)⟩)
  have yS:=er ag (v:=z)
  have hab:=em (G:=G) P i₀
  have yK:=Finset.card_erase_of_mem aS.1
  have mQ:1≤#(au G P i₀):=Finset.card_pos.mpr ⟨w,aS.1⟩
  have yW:=aN z; omega
 let BN:=(aB G P i₀ x₀).filter fun y ↦
  (G.neighborFinset y∩aY G P i₀ w).Nonempty
 let BM:=aB G P i₀ x₀ \ BN
 have yl:#BN≤(s - #(bf G P i₀ w))*#(af G P i₀):=by
  calc #BN=∑ _y∈ BN,1:=by simp
   _≤∑ y∈ BN,#(G.neighborFinset y∩aY G P i₀ w):=
     Finset.sum_le_sum fun _ hy ↦ Finset.card_pos.mpr (Finset.mem_filter.mp hy).2
   _≤∑ y∈ aB G P i₀ x₀,#(G.neighborFinset y∩aY G P i₀ w):=
     Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
   _=∑ z∈ aY G P i₀ w,#(G.neighborFinset z∩aB G P i₀ x₀):=
     kO _ _
   _≤∑ _z∈ aY G P i₀ w,#(af G P i₀):=Finset.sum_le_sum qT
   _=(s - #(bf G P i₀ w))*#(af G P i₀):=by
     rw [Finset.sum_const,aY,Finset.card_sdiff_of_subset jl,lR,
      smul_eq_mul]
 have qN:∀ y∈ BM,2≤#(G.neighborFinset y∩bf G P i₀ w):=fun y hy ↦ by
  obtain ⟨hyB,uK⟩:=Finset.mem_sdiff.mp hy
  have uJ:G.neighborFinset y∩aY G P i₀ w=∅:=
   Finset.not_nonempty_iff_eq_empty.mp fun h ↦ uK (Finset.mem_filter.mpr ⟨hyB,h⟩)
  have hPM:G.neighborFinset y∩P w=G.neighborFinset y∩bf G P i₀ w:=by
   rw [← Finset.union_sdiff_of_subset jl,← aY,
    Finset.inter_union_distrib_left,uJ,Finset.union_empty]
  have bD:1≤#(G.neighborFinset y∩bf G P i₀ w):=hPM ▸
   Finset.card_pos.mpr (iB hs hno ag hyB aS.1)
  by_contra hlt; obtain ⟨x,gh⟩:=Finset.card_eq_one.mp
   (by omega:#(G.neighborFinset y∩bf G P i₀ w)=1)
  exact kv hs ih_r aN hno ag aS
   (Finset.mem_inter.mp (gh ▸ Finset.mem_singleton_self x)).2
   (fA.mpr ⟨hyB,hPM.trans gh⟩)
 have yk:2*#BM≤2*(#(bf G P i₀ w)*#(af G P i₀)):=
  calc 2*#BM=∑ _y∈ BM,2:=by rw [Finset.sum_const,smul_eq_mul,mul_comm]
   _≤∑ y∈ BM,#(G.neighborFinset y∩bf G P i₀ w):=Finset.sum_le_sum qN
   _≤∑ y∈ aB G P i₀ x₀,#(G.neighborFinset y∩bf G P i₀ w):=
     Finset.sum_le_sum_of_subset Finset.sdiff_subset
   _=∑ x∈ bf G P i₀ w,#(G.neighborFinset x∩aB G P i₀ x₀):=
     kO _ _
   _≤∑ _x∈ bf G P i₀ w,2*#(af G P i₀):=Finset.sum_le_sum qS
   _=2*(#(bf G P i₀ w)*#(af G P i₀)):=by
     rw [Finset.sum_const,smul_eq_mul,mul_left_comm]
 have ym:#BN+#BM=#(af G P i₀)*s+1:=by
  rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
   Finset.union_sdiff_of_subset (Finset.filter_subset _ _),gP ag]
 have yR:(s - #(bf G P i₀ w))*#(af G P i₀)+
   #(bf G P i₀ w)*#(af G P i₀)=#(af G P i₀)*s:=by
  rw [← add_mul,Nat.sub_add_cancel t4,mul_comm]
 omega
lemma u8 [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (hs:1≤ s)
  (ih_r:ds.{u} r) (aN:∀ v,G.degree v< r) (hno:cm G r s)
  {i₀ w:Fin r} {x₀ z:V} (ag:aZ G s P i₀ x₀)
  (bC:fM G s P i₀) (aS:dt G P i₀ w) (hzw:z∈ P w):
  G.IsClique (bN G P i₀ x₀ w z:Set V):=by
 intro u hu y hy huy; by_contra ia; obtain ⟨hyB,fu⟩:=fA.mp hy
 obtain ⟨x',nt⟩:=nS aS.1 aS.2.1
 have uD:x'≠z:=fun h ↦
  kv hs ih_r aN hno ag aS (h ▸ nt) hu
 obtain ⟨uC,j₀,j4,uB⟩:=eT.mp nt
 obtain ⟨QB,gX,eN⟩:=n9 hs ih_r aN hno ag ag
  (fun _ _ ↦ rfl) aS.1 aS.2.1 hzw (Finset.Subset.refl _) hu
 let P':Fin r→ Finset V:=fun c ↦
  if c∈ af G P i₀ then QB c else if c=w then insert u ((P w).erase z) else P c
 have hwB:w∉af G P i₀:=fun h ↦ (cJ.mp h) aS.1
 have jm:∀ c∈(au G P i₀).erase w,P' c=P c:=fun c hc ↦ by
  simp only [↓reduceIte,P',show c∉af G P i₀ from
   fun h ↦ (cJ.mp h) (Finset.mem_of_mem_erase hc),Finset.ne_of_mem_erase hc]
 have lM:∀ j∈(au G P i₀).erase w,j∈ au G P' i₀:=fun j hj ↦
  let ⟨L,hnd,hwL⟩:=aS.n7 hj
  cK.mpr (bp.mono (Finset.subset_univ _)
   ⟨L,hnd,hwL.v6 fun a ha b' hb' ⟨hab,q,hqa,hqn⟩ ↦
    ⟨hab,q,(jm a ha).symm ▸ hqa,fun v hv ↦ hqn v (jm b' hb' ▸ hv)⟩⟩)
 have ns:w∈ au G P' i₀:=cK.mpr
  (bp.iP (Finset.mem_univ w) ⟨(Finset.ne_of_mem_erase j4).symm,x',by
   simp only [P',hwB,↓reduceIte]
   exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨uD,uC⟩),
   fun v hv ↦ uB v (jm j₀ j4 ▸ hv)⟩ (cK.mp (lM j₀ j4)))
 obtain ⟨cStar,jU,uL⟩:=gX y (Finset.mem_erase.mpr ⟨huy.symm,hyB⟩)
 have tj:cStar∈ au G P' i₀:=by
  refine cK.mpr (bp.iP (Finset.mem_univ cStar)
   ⟨fun (h:cStar=w) ↦ hwB (h ▸ jU),y,by simp only [↓reduceIte,P',jU,uL],?_⟩
   (cK.mp ns))
  simp only [P',hwB,↓reduceIte]; intro v hv ay
  rcases Finset.mem_insert.mp hv with rfl | hv'
  ·exact ia ay.symm
  ·have nn:v∈ G.neighborFinset y∩P w:=
    Finset.mem_inter.mpr ⟨(mem_neighborFinset G y v).mpr ay,Finset.mem_of_mem_erase hv'⟩
   rw [fu,Finset.mem_singleton] at nn; exact (Finset.ne_of_mem_erase hv') nn
 have yG:#(au G P i₀)+1≤#(au G P' i₀):=by
  rw [← Finset.card_insert_of_notMem (cJ.mp jU)]
  refine Finset.card_le_card fun c hc ↦ (Finset.mem_insert.mp hc).elim (·▸ tj)
   fun hcA ↦ if hcw:c=w then hcw ▸ ns
    else lM c (Finset.mem_erase.mpr ⟨hcw,hcA⟩)
 have hab:=em (G:=G) P i₀
 have yF:=em (G:=G) P' i₀
 have yN:=bC P' i₀ z eN; omega
lemma pn [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  (hs:1≤ s) (ih_r:ds.{u} r) (aN:∀ v,G.degree v< r) (hno:cm G r s)
  {i₀ w:Fin r} {x₀ z y:V} (ag:aZ G s P i₀ x₀)
  (bC:fM G s P i₀) (aS:dt G P i₀ w) (hzw:z∈ P w)
  (hy:y∈ bN G P i₀ x₀ w z):
  #(bN G P i₀ x₀ w z)≤#(G.neighborFinset y∩aB G P i₀ x₀)+1:=by
 have hcl:=u8 hs ih_r aN hno ag bC aS hzw
 have hle:=Finset.card_le_card (show (bN G P i₀ x₀ w z).erase y⊆
   G.neighborFinset y∩aB G P i₀ x₀ from fun u hu ↦
  let ⟨huy,huS⟩:=Finset.mem_erase.mp hu
  Finset.mem_inter.mpr ⟨(mem_neighborFinset G y u).mpr (hcl hy huS huy.symm),
   (fA.mp huS).1⟩)
 rw [Finset.card_erase_of_mem hy] at hle
 have bD:1≤#(bN G P i₀ x₀ w z):=Finset.card_pos.mpr ⟨y,hy⟩; omega
def bt [Fintype V] [DecidableEq V] (G:SimpleGraph V)
  [DecidableRel G.Adj] {r:ℕ} (P:Fin r→ Finset V) (i₀:Fin r) (x₀:V) (M:ℕ)
  (c:Fin r) (z y:V):ℕ:=
 if y∈ bN G P i₀ x₀ c z then M/#(bN G P i₀ x₀ c z) else 0
lemma vw [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {M:ℕ}
  (hs:1≤ s) (ih_r:ds.{u} r) (aN:∀ v,G.degree v< r) (hno:cm G r s)
  {i₀:Fin r} {x₀ y:V} (ag:aZ G s P i₀ x₀) (bC:fM G s P i₀)
  (jk:∀ n,0< n→ n≤#(af G P i₀)→ n∣M)
  {K:Finset (Fin r)} (fr:#(af G P i₀)≤#K)
  (jj:K⊆au G P i₀) (gW:∀ c∈ K,dt G P i₀ c)
  (hyB:y∈ aB G P i₀ x₀):#K*M≤#(af G P i₀)*
   ∑ c∈ K,∑ z∈ aY G P i₀ c,bt G P i₀ x₀ M c z y:=by
 have hab:=em (G:=G) P i₀
 let dB:=#(G.neighborFinset y∩aB G P i₀ x₀)
 let K₁:=K.filter fun c ↦ #(G.neighborFinset y∩P c)=1; let K₂:=K \ K₁
 have qR:K₂⊆au G P i₀:=Finset.sdiff_subset.trans jj
 have qQ:#K₁+#K₂=#K:=by
  rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
   Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
 have yI:#K₂+#(au G P i₀)≤#(G.neighborFinset y∩(au G P i₀).biUnion P):=by
  rw [k8 ag]
  have bY:∑ c∈ au G P i₀,(1+if c∈ K₂ then 1 else 0)≤
    ∑ c∈ au G P i₀,#(G.neighborFinset y∩P c):=Finset.sum_le_sum fun c hcA ↦ by
   have bD:1≤#(G.neighborFinset y∩P c):=
    Finset.card_pos.mpr (iB hs hno ag hyB hcA)
   split_ifs with hc₂
   ·obtain ⟨hcK,tm⟩:=Finset.mem_sdiff.mp hc₂
    have yQ:#(G.neighborFinset y∩P c)≠1:=
     fun h1 ↦ tm (Finset.mem_filter.mpr ⟨hcK,h1⟩)
    omega
   ·omega
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,Finset.sum_boole,
   Nat.cast_id,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr qR] at bY; omega
 have yJ:#K₂+dB+1≤#(af G P i₀):=by
  have hsp:=er ag (v:=y)
  change dB+_=_ at hsp; have hdy:=aN y; omega
 have t5:#K*(dB+1)≤#K₁*#(af G P i₀):=by
  have h1:#K₂*#(af G P i₀)≤#K*(#(af G P i₀) - (dB+1)):=
   (Nat.mul_le_mul_right _ (by omega:#K₂≤#(af G P i₀) - (dB+1))).trans
    (by rw [mul_comm]; exact Nat.mul_le_mul_right _ fr)
  have h2:#K*(#(af G P i₀) - (dB+1))+#K*(dB+1)=
    #K*#(af G P i₀):=by rw [← mul_add,Nat.sub_add_cancel (by omega)]
  have h3:#K₁*#(af G P i₀)+#K₂*#(af G P i₀)=
    #K*#(af G P i₀):=by rw [← add_mul,qQ]
  omega
 have tl:∀ c∈ K₁,M≤(dB+1)*
   ∑ z∈ aY G P i₀ c,bt G P i₀ x₀ M c z y:=fun c hc₁ ↦ by
  obtain ⟨hcK,tk⟩:=Finset.mem_filter.mp hc₁
  have aS:=gW c hcK; obtain ⟨z₀,ny⟩:=Finset.card_eq_one.mp tk
  have nz:z₀∈ P c:=(Finset.mem_inter.mp (ny ▸ Finset.mem_singleton_self z₀)).2
  have fu:y∈ bN G P i₀ x₀ c z₀:=fA.mpr ⟨hyB,ny⟩
  have uQ:z₀∈ aY G P i₀ c:=nO.mpr
   ⟨nz,fun hzM ↦ kv hs ih_r aN hno ag aS hzM fu⟩
  have nj:=pn hs ih_r aN hno ag bC aS
   nz fu
  have tI:=jk _ (Finset.card_pos.mpr ⟨y,fu⟩) (nj.trans (by omega))
  have ue:=Finset.single_le_sum (f:=fun z ↦ bt G P i₀ x₀ M c z y)
   (fun _ _ ↦ Nat.zero_le _) uQ
  calc M=#(bN G P i₀ x₀ c z₀)*(M/#(bN G P i₀ x₀ c z₀)):=
      (Nat.mul_div_cancel' tI).symm
   _≤(dB+1)*(M/#(bN G P i₀ x₀ c z₀)):=Nat.mul_le_mul_right _ nj
   _=(dB+1)*bt G P i₀ x₀ M c z₀ y:=by simp [bt,fu]
   _≤(dB+1)*∑ z∈ aY G P i₀ c,bt G P i₀ x₀ M c z y:=
      Nat.mul_le_mul_left _ ue
 have ui:#K₁*M≤(dB+1)*
   ∑ c∈ K,∑ z∈ aY G P i₀ c,bt G P i₀ x₀ M c z y:=
  calc #K₁*M=∑ _c∈ K₁,M:=by rw [Finset.sum_const,smul_eq_mul]
   _≤∑ c∈ K₁,(dB+1)*∑ z∈ aY G P i₀ c,bt G P i₀ x₀ M c z y:=
     Finset.sum_le_sum tl
   _=(dB+1)*∑ c∈ K₁,∑ z∈ aY G P i₀ c,bt G P i₀ x₀ M c z y:=
     Finset.mul_sum .. |>.symm
   _≤(dB+1)*∑ c∈ K,∑ z∈ aY G P i₀ c,bt G P i₀ x₀ M c z y:=
     Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
 set S:=∑ c∈ K,∑ z∈ aY G P i₀ c,bt G P i₀ x₀ M c z y
 refine Nat.le_of_mul_le_mul_left (c:=dB+1) ?_ (Nat.succ_pos dB)
 calc (dB+1)*(#K*M)=(#K*(dB+1))*M:=by rw [← mul_assoc,mul_comm (dB+1) #K]
  _≤(#K₁*#(af G P i₀))*M:=Nat.mul_le_mul_right M t5
  _=#(af G P i₀)*(#K₁*M):=by rw [mul_comm #K₁,mul_assoc]
  _≤#(af G P i₀)*((dB+1)*S):=Nat.mul_le_mul_left _ ui
  _=(dB+1)*(#(af G P i₀)*S):=by
    rw [← mul_assoc,mul_comm #(af G P i₀),mul_assoc]
lemma qn [Fintype V] [DecidableRel G.Adj] (hs:1≤ s)
  (ih_r:ds.{u} r) (aN:∀ v,G.degree v< r) (hno:cm G r s)
  {i₀:Fin r} {x₀:V} (ag:aZ G s P i₀ x₀) (bC:fM G s P i₀)
  (f8:1≤#(af G P i₀)) {K:Finset (Fin r)}
  (fr:#(af G P i₀)≤#K) (jj:K⊆au G P i₀)
  (gW:∀ c∈ K,dt G P i₀ c):False:=by
 classical
 obtain ⟨M,lQ,jk⟩:
   ∃ M:ℕ,0< M∧∀ n,0< n→ n≤#(af G P i₀)→ n∣M:=
  ⟨(#(af G P i₀))!,Nat.factorial_pos _,fun _ ↦ Nat.dvd_factorial⟩
 have uj:∀ c∈ K,∀ z∈ aY G P i₀ c,
   ∑ y∈ aB G P i₀ x₀,bt G P i₀ x₀ M c z y≤ M:=fun c _ z _ ↦ by
  have ai:bN G P i₀ x₀ c z⊆aB G P i₀ x₀:=fun _ hy ↦ (fA.mp hy).1
  have kf:∀ y∈ bN G P i₀ x₀ c z,
    bt G P i₀ x₀ M c z y=M/#(bN G P i₀ x₀ c z):=
   fun y hy ↦ by simp only [bt,hy,↓reduceIte]
  rw [← Finset.sum_subset ai (fun y _ hy ↦ by simp only [bt,hy,↓reduceIte]),
   Finset.sum_congr rfl kf,Finset.sum_const,smul_eq_mul]
  exact Nat.mul_div_le M _
 have qU:∀ c∈ K,#(aY G P i₀ c)≤ s - 1:=fun c hcK ↦ by
  have aS:=gW c hcK
  have lQ:=Finset.card_pos.mpr (nS aS.1 aS.2.1)
  rw [aY,Finset.card_sdiff_of_subset (fun _ hx ↦ (eT.mp hx).1),
   ag.card_other c aS.2.1]; omega
 have un:∑ c∈ K,∑ z∈ aY G P i₀ c,
   ∑ y∈ aB G P i₀ x₀,bt G P i₀ x₀ M c z y≤#K*((s - 1)*M):=
  calc _≤∑ c∈ K,∑ _z∈ aY G P i₀ c,M:=
     Finset.sum_le_sum fun c hc ↦ Finset.sum_le_sum (uj c hc)
   _≤∑ _c∈ K,(s - 1)*M:=Finset.sum_le_sum fun c hc ↦ by
     rw [Finset.sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right M (qU c hc)
   _=#K*((s - 1)*M):=by rw [Finset.sum_const,smul_eq_mul]
 have um:(#(af G P i₀)*s+1)*(#K*M)≤#(af G P i₀)*
   ∑ c∈ K,∑ z∈ aY G P i₀ c,
    ∑ y∈ aB G P i₀ x₀,bt G P i₀ x₀ M c z y:=
  calc (#(af G P i₀)*s+1)*(#K*M)
    =∑_y∈ aB G P i₀ x₀,#K*M:=by rw [Finset.sum_const,gP ag,smul_eq_mul]
   _≤∑ y∈ aB G P i₀ x₀,#(af G P i₀)*
      ∑ c∈ K,∑ z∈ aY G P i₀ c,bt G P i₀ x₀ M c z y:=
     Finset.sum_le_sum fun y hyB ↦ vw hs ih_r aN hno ag bC
      jk fr jj gW hyB
   _=#(af G P i₀)*∑ y∈ aB G P i₀ x₀,
      ∑ c∈ K,∑ z∈ aY G P i₀ c,bt G P i₀ x₀ M c z y:=
     Finset.mul_sum .. |>.symm
   _=#(af G P i₀)*∑ c∈ K,∑ z∈ aY G P i₀ c,
      ∑ y∈ aB G P i₀ x₀,bt G P i₀ x₀ M c z y:=by
     congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
 have ug:#(af G P i₀)*(#K*((s - 1)*M))<
   (#(af G P i₀)*s+1)*(#K*M):=
  calc #(af G P i₀)*(#K*((s - 1)*M))
    ≤ #(af G P i₀)*(#K*(s*M)):=
     Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right M (Nat.sub_le s 1)))
   _=(#(af G P i₀)*s)*(#K*M):=by simp only [mul_assoc,mul_left_comm #K s]
   _<(#(af G P i₀)*s+1)*(#K*M):=Nat.mul_lt_mul_of_pos_right
     (Nat.lt_succ_self _) (Nat.mul_pos (lt_of_lt_of_le f8 fr) lQ)
 exact not_lt_of_ge (um.trans (Nat.mul_le_mul_left _ un)) ug
lemma qo [Fintype V] [DecidableRel G.Adj] (hs:1≤ s)
  (ih_r:ds.{u} r) (aN:∀ v,G.degree v< r) (hno:cm G r s)
  {P₀:Fin r→ Finset V} {i₀₀:Fin r} {x₀₀:V}
  (tq:aZ G s P₀ i₀₀ x₀₀):False:=by
 classical
 have hex:∃ b,∃ (P:Fin r→ Finset V) (i₀:Fin r) (x₀:V),
   aZ G s P i₀ x₀∧#(af G P i₀)=b:=
  ⟨#(af G P₀ i₀₀),P₀,i₀₀,x₀₀,tq,rfl⟩
 obtain ⟨P,i₀,x₀,ag,tf⟩:=Nat.find_spec hex
 have bC:fM G s P i₀:=
  fun P' i₀' x₀' h' ↦ tf ▸ Nat.find_min' hex ⟨P',i₀',x₀',h',rfl⟩
 obtain ⟨f8,mT⟩:=nW hs aN hno ag
 have mQ:1≤#(au G P i₀):=Finset.card_pos.mpr ⟨i₀,d0 G P i₀⟩
 have hab:=em (G:=G) P i₀
 by_cases ha1:#(au G P i₀)=1
 ·have yn:#(af G P i₀)*s+1≤
    ∑ x∈ P i₀,#(G.neighborFinset x∩aB G P i₀ x₀):=by
   rw [← kO,← gP ag]
   calc #(aB G P i₀ x₀)=∑ _y∈ aB G P i₀ x₀,1:=by simp
    _≤∑ y∈ aB G P i₀ x₀,#(G.neighborFinset y∩P i₀):=Finset.sum_le_sum fun y hy ↦
      Finset.card_pos.mpr (iB hs hno ag hy
       (d0 G P i₀))
  have yp:∑ x∈ P i₀,#(G.neighborFinset x∩aB G P i₀ x₀)≤
    (s - 1)*#(af G P i₀):=
   calc
    _≤∑ _x∈ P i₀,#(af G P i₀):=Finset.sum_le_sum fun x _ ↦ by
      have h1:=er ag (v:=x); have h2:=aN x; omega
    _=(s - 1)*#(af G P i₀):=by simp [ag.card_target]
  have yP:(s - 1)*#(af G P i₀)≤#(af G P i₀)*s:=by
   rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.sub_le s 1)
  omega
 ·by_cases yE:#(au G P i₀)≤#(af G P i₀)+1
  ·obtain ⟨c,hc⟩:=Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem (d0 G P i₀)]; omega:
     0<#((au G P i₀).erase i₀))
   obtain ⟨w,_,aS⟩:=lx
    (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc)
   exact nT hs ih_r aN hno ag aS fun x _ ↦ by
    have h1:=er ag (v:=x); have h2:=aN x; omega
  ·obtain ⟨vStar,up,uq⟩:=Finset.exists_min_image
    ((au G P i₀).filter fun v ↦ #(af G P i₀)+1≤#(a7 G P i₀ v))
    (fun v ↦ #(a7 G P i₀ v))
    ⟨i₀,Finset.mem_filter.mpr ⟨d0 G P i₀,by rw [lq]; omega⟩⟩
   obtain ⟨nm,yU⟩:=Finset.mem_filter.mp up
   let K:=(a7 G P i₀ vStar).erase vStar
   have fr:#(af G P i₀)≤#K:=by
    rw [Finset.card_erase_of_mem (fx nm)]; omega
   have lO:∀ c∈ K,#(a7 G P i₀ c)≤#(af G P i₀):=fun c hc ↦ by
    obtain ⟨hcv,jY⟩:=Finset.mem_erase.mp hc
    have hlt:=Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
     ⟨jc jY,
      fun hEq ↦ hcv (lr jY (hEq ▸ fx nm))⟩)
    by_contra hgt; exact not_le_of_gt hlt (uq c (Finset.mem_filter.mpr
     ⟨fb P i₀ vStar jY,by omega⟩))
   have lP:∀ c∈ K,c≠i₀:=fun c hcK h ↦ by
    have hle:=lO c hcK; rw [h,lq] at hle; omega
   by_cases mY:∃ c∈ K,2≤#(a7 G P i₀ c)
   ·obtain ⟨c,hcK,hc2⟩:=mY
    obtain ⟨w,hwD,aS⟩:=lx
     (fb P i₀ vStar (Finset.mem_of_mem_erase hcK)) (lP c hcK)
    have hwc:w≠c:=fun h ↦ by rw [← h,aS.2.2] at hc2; simp at hc2
    refine nT hs ih_r aN hno ag aS fun x hxM ↦ ?_
    have qP:#(au G P i₀) - #(af G P i₀)≤
      #(au G P i₀ \ a7 G P i₀ c):=by
     rw [Finset.card_sdiff_of_subset (fb P i₀ c)]
     have hle:=lO c hcK; omega
    have qM:=qP.trans (i3 (v:=x) ag
     Finset.sdiff_subset fun j hj ↦ by
      obtain ⟨hjA,m5⟩:=Finset.mem_sdiff.mp hj
      by_contra dY; rw [Finset.not_nonempty_iff_eq_empty] at dY
      exact m5 (oU hwD hwc hjA
       ⟨fun h ↦ m5 (h ▸ hwD),x,(eT.mp hxM).1,fun u hu ay ↦
        Finset.notMem_empty u (dY ▸ Finset.mem_inter.mpr
         ⟨(mem_neighborFinset G x u).mpr ay,hu⟩)⟩))
    have h1:=er ag (v:=x); have h2:=aN x; omega
   ·refine qn hs ih_r aN hno ag bC f8 fr
     ((Finset.erase_subset _ _).trans (fb P i₀ vStar)) fun c hcK ↦ ?_
    have hcA:=fb P i₀ vStar (Finset.mem_of_mem_erase hcK)
    have t3:#(a7 G P i₀ c)≤1:=by by_contra hgt; exact mY ⟨c,hcK,by omega⟩
    have jW:=fx hcA
    obtain ⟨u,hu⟩:=Finset.card_eq_one.mp
     (le_antisymm t3 (Finset.card_pos.mpr ⟨c,jW⟩))
    rw [hu,Finset.mem_singleton] at jW; exact ⟨hcA,lP c hcK,jW ▸ hu⟩
lemma qh:
  ∀ (r:ℕ),1≤ r→∀ (s:ℕ) {W:Type u} [Fintype W]
   (G:SimpleGraph W) [DecidableRel G.Adj],Fintype.card W=r*s→(∀v,G.degree v< r)→
   ∃ c:G.Coloring (Fin r),∀ i:Fin r,#(aR c i)=s:=by
 intro r; refine Nat.strong_induction_on r fun r ih_r hr s W _ G _ hW aN ↦ ?_
 by_cases hr1:r=1
 ·subst hr1
  let c:G.Coloring (Fin 1):=Coloring.mk (fun _ ↦ 0) fun {u v} ay _ ↦ by
   have h1:1≤ G.degree u:=Finset.card_pos.mpr ⟨v,(mem_neighborFinset G u v).mpr ay⟩
   have h2:=aN u; omega
  refine ⟨c,fun i ↦ ?_⟩
  have hh:aR c i=Finset.univ:=by ext v; simp [Subsingleton.elim (c v) i]
  rw [hh,Finset.card_univ,hW,one_mul]
 ·cases s with
  | zero=>
   rw [mul_zero] at hW; have:IsEmpty W:=Fintype.card_eq_zero_iff.mp hW
   exact ⟨Coloring.ofIsEmpty,fun _ ↦ Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _)⟩
  | succ s₀=>
   let s:=s₀+1; have hs:1≤ s:=Nat.succ_pos s₀; classical
   suffices rC:∀ (m:ℕ) (H:SimpleGraph W) [DecidableRel H.Adj],
     #H.edgeFinset=m→(∀v,H.degree v< r)→
     ∃ c:H.Coloring (Fin r),∀ i:Fin r,#(aR c i)=s from
    rC #G.edgeFinset G rfl aN
   intro m; induction m with
   | zero=>
    intro H _ hm _
    have qO:H=⊥:=by
     ext u v; simp only [bot_adj,iff_false]; intro ay
     have be:s(u,v)∈ H.edgeFinset:=mem_edgeFinset.mpr ay
     exact Finset.notMem_empty _ (Finset.card_eq_zero.mp hm ▸ be)
    let e:W≃ Fin r×Fin s:=(Fintype.equivFinOfCardEq hW).trans finProdFinEquiv.symm
    let c:H.Coloring (Fin r):=
     Coloring.mk (fun v ↦ (e v).1) fun ay _ ↦ by rw [qO] at ay; exact ay
    refine ⟨c,fun i ↦ ?_⟩
    have j0:aR c i=(Finset.univ:Finset (Fin s)).map
      ⟨fun q ↦ e.symm (i,q),fun _ _ h ↦ (Prod.ext_iff.mp (e.symm.injective h)).2⟩:=by
     ext v; simp only [cI,Finset.mem_map,Finset.mem_univ,true_and]
     change (e v).1=i↔∃ a:Fin s,e.symm (i,a)=v
     exact ⟨fun hv ↦ ⟨(e v).2,by rw [← hv,Prod.eta,e.symm_apply_apply]⟩,
      by rintro ⟨q,rfl⟩; simp⟩
    rw [j0,Finset.card_map,Finset.card_univ,Fintype.card_fin]
   | succ m ih_m=>
    intro H _ hm lN
    obtain ⟨e₀,he₀⟩:=Finset.card_pos.mp (by omega:0<#H.edgeFinset)
    induction e₀ using Sym2.ind with | _ u₀ v₀=>
     let H₀:=H.deleteEdges (({s(u₀,v₀)}:Finset (Sym2 W)):Set (Sym2 W))
     have hm₀:#H₀.edgeFinset=m:=by
      dsimp only [H₀]; rw [edgeFinset_deleteEdges,Finset.sdiff_singleton_eq_erase,
       Finset.card_erase_of_mem he₀,hm]; rfl
     obtain ⟨c₀,hc₀⟩:=ih_m H₀ hm₀ fun v ↦
      (degree_le_of_le (deleteEdges_le _):H₀.degree v≤ H.degree v).trans_lt (lN v)
     by_cases ni:c₀ u₀=c₀ v₀
     ·by_contra hno; let i₀:=c₀ u₀
      let P:Fin r→ Finset W:=
       fun i ↦ if i=i₀ then (aR c₀ i₀).erase u₀ else aR c₀ i
      have ic:∀ i,P i⊆aR c₀ i:=fun i ↦ by
       dsimp only [P]; split_ifs with hi
       exacts [hi ▸ Finset.erase_subset _ _,Finset.Subset.refl _]
      have j9:∀ i,u₀∉P i:=fun i ↦ by
       dsimp only [P]; split_ifs with hi
       exacts [Finset.notMem_erase u₀ _,fun h ↦ hi ((cI c₀ i u₀).mp h).symm]
      refine qo (P₀:=P) (i₀₀:=i₀) (x₀₀:=u₀) hs
       (fun b' hb' te s' {W'} _ H' _ hW' hH' ↦ ih_r b' hb' te s' H' hW' hH') lN hno
       ⟨j9,fun i₁ _ i₂ _ hne ↦ (gR c₀ hne).mono (ic i₁) (ic i₂),
        fun v ut ↦ ⟨c₀ v,by
         dsimp only [P]; split_ifs with hi
         exacts [Finset.mem_erase.mpr ⟨ut,(cI c₀ i₀ v).mpr hi⟩,
          (cI c₀ (c₀ v) v).mpr rfl]⟩,
        fun i a ha b hb hab ay ↦ kj c₀ i (ic i ha) (ic i hb) hab
         (deleteEdges_adj.mpr ⟨ay,by simp [show s(a,b)≠s(u₀,v₀) from fun he ↦
          (Sym2.eq_iff.mp he).elim (fun h ↦ j9 i (h.1 ▸ ha))
           (fun h ↦ j9 i (h.2 ▸ hb))]⟩),
        by simp only [P,↓reduceIte,Finset.card_erase_of_mem
          ((cI c₀ i₀ u₀).mpr rfl),hc₀ i₀],
        fun i hi ↦ by simp only [P,hi,↓reduceIte,hc₀ i]⟩
     ·refine ⟨Coloring.mk c₀ fun {a b} hab hEq ↦ ?_,hc₀⟩
      by_cases he:s(a,b)=s(u₀,v₀)
      ·exact (Sym2.eq_iff.mp he).elim (fun ⟨h1,h2⟩ ↦ ni (h1 ▸ h2 ▸ hEq))
        (fun ⟨h1,h2⟩ ↦ ni (h1 ▸ h2 ▸ hEq).symm)
      ·exact c₀.valid (deleteEdges_adj.mpr ⟨hab,by simp [he]⟩) hEq
end KiersteadKostochka
section HajnalSzemeredi
variable {V:Type*}
lemma jf {G:SimpleGraph V} [Fintype V]
  [DecidableRel G.Adj] {r:ℕ} (hr:1≤ r) (aN:∀ v,G.degree v< r):
  ∃ c:G.Coloring (Fin r),∀ i j,#(aR c i)≤#(aR c j)+1:=by
 classical
 let n:=Fintype.card V; let s:=(n+r - 1)/r; let t:=r*s - n
 have tE:r*s+(n+r - 1) % r=n+r - 1:=Nat.div_add_mod (n+r - 1) r
 have yO:(n+r - 1) % r< r:=Nat.mod_lt (n+r - 1) hr
 have yT:t< r:=by dsimp only [t]; omega
 let G':SimpleGraph (V ⊕ Fin t):=G ⊕g (⊤:SimpleGraph (Fin t))
 have tn:Fintype.card (V ⊕ Fin t)=r*s:=by
  rw [Fintype.card_sum,Fintype.card_fin]; change n+t=r*s; dsimp only [t]; omega
 have tB:∀ x:V ⊕ Fin t,@degree _ G' x (Fintype.ofFinite _)< r:=fun x ↦ by
  have tC:@degree _ G' x (Fintype.ofFinite _)=#(Finset.univ.filter (G'.Adj x)):=by
   have:DecidableRel G'.Adj:=Classical.decRel G'.Adj
   rw [← card_neighborFinset_eq_degree (G:=G')]; congr 1; ext y; simp [mem_neighborFinset]
  rw [tC]; cases x with
  | inl v=>
   rw [show Finset.univ.filter (G'.Adj (.inl v))=
     (G.neighborFinset v).map ⟨Sum.inl,Sum.inl_injective⟩ from by
    ext (v' | j')<;> simp [G',mem_neighborFinset],Finset.card_map,
    card_neighborFinset_eq_degree]
   exact aN v
  | inr j=>
   rw [show Finset.univ.filter (G'.Adj (.inr j))=
     ((Finset.univ:Finset (Fin t)).erase j).map ⟨Sum.inr,Sum.inr_injective⟩ from by
    ext (v' | j')<;> simp [G',eq_comm],Finset.card_map,
    Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,Fintype.card_fin]
   omega
 obtain ⟨c',hc'⟩:=@qh r hr s (V ⊕ Fin t) _ G'
  (Classical.decRel G'.Adj) tn (fun x ↦ by convert tB x)
 let c:G.Coloring (Fin r):=c'.sumLeft
 have mZ:∀ i:Fin r,#(aR c i)+#(aR c'.sumRight i)=s:=fun i ↦ by
  rw [← Finset.card_disjSum,show (aR c i).disjSum (aR c'.sumRight i)=aR c' i from by
   ext (v | j)<;> simp [c,Coloring.sumLeft,Coloring.sumRight],hc' i]
 have nh:∀ i:Fin r,#(aR c'.sumRight i)≤1:=fun i ↦
  Finset.card_le_one_iff.mpr fun {a b} ha hb ↦ by
   by_contra hab; exact c'.sumRight.valid (hab:(⊤:SimpleGraph (Fin t)).Adj a b)
    (((cI c'.sumRight i a).mp ha).trans ((cI c'.sumRight i b).mp hb).symm)
 refine ⟨c,fun i j ↦ ?_⟩
 have:=mZ i; have:=mZ j; have:=nh i; have:=nh j; omega
end HajnalSzemeredi
end Ks.Equitable
namespace Ks.am
open Ks.aF
variable {I V:Type*} [Fintype I] [Fintype V] {m:ℕ} {b:ℕ→ℝ}
lemma xL {p:Law I} {q:I→ Law (Fin m→ V)}
  (hq:∀ i,fQ (q i) id b):
  fQ (p.mix q) id b:=by
 rw [ol]
 intro i hi y x
 rw [Law.nQ,Law.nQ,← p.el]
 exact p.b9 (fun z _=> ol.mp (hq z) i hi y x)
def wE (v:V) (w:Fin m→ V):Fin (m+1)→ V:=Fin.cons v w
end Ks.am
namespace Ks.am
variable {I V:Type*} [Fintype I] {t:ℝ}
end Ks.am
namespace Ks.am
variable {I V:Type*} [Fintype I]
end Ks.am
namespace Ks.am
open Ks.aF
variable {V:Type*} {W:Finset V}
lemma qB (S:Finset V) (hs:S⊆W):
  ∑ x∈ W,ax (x∈ S)=(S.card:ℝ):=by
 rw [← Finset.sum_subset hs (f:=fun x=> ax (x∈ S))
  (fun i _ hn=> by simp [ax,hn])]
 rw [Finset.sum_congr rfl (g:=fun _=>(1:ℝ)) (fun x hx=> by simp [ax,hx])]
 simp
end Ks.am
namespace Ks
variable {V:Type*} (G:SimpleGraph V)
noncomputable def degreeInto (v:V) (S:Set V):ℕ:=
 (G.neighborSet v∩S).ncard
noncomputable def inducedEdges (S:Set V):ℕ:=
 Nat.card (G.induce S).edgeSet
noncomputable def orderedNeighborhoodEdges (v:V):ℕ:=
 Nat.card (G.induce (G.neighborSet v)).Dart
variable [Fintype V] [DecidableRel G.Adj]
end Ks
namespace Ks.am
open Ks.aF
variable {V:Type*} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj]
 {x v:V} {W S Z:Finset V} {m j h k:ℕ} {b:ℕ→ℝ} {r:ℝ}
def aL (G:SimpleGraph V) [DecidableRel G.Adj] (v:V):=insert v (G.neighborFinset v)
lemma bz:x∈ aL G v↔x=v∨G.Adj v x:=by simp [aL]
lemma ov:x∈ aL G v↔v∈ aL G x:=by
 rw [bz,bz,eq_comm,G.adj_comm]
lemma la:(aL G v).card=G.degree v+1:=by
 rw [aL,Finset.card_insert_of_notMem (by simp),G.card_neighborFinset_eq_degree]
def i4 (x:V) (w:Fin j→ V):=x∈ Finset.univ.image w
def ip (p:Law (Fin j→ V)) (x:V):=p.az (i4 x)
structure gD (G:SimpleGraph V) (W:Finset V) (w:Fin j→ V):Prop where
 mem:∀ i,w i∈ W
 inj:Function.Injective w
 free:∀ i k,¬ G.Adj (w i) (w k)
lemma gD.cons {w:Fin j→ V} (hw:gD G S w) (hv:v∈ W)
  (hs:S⊆W \ aL G v):gD G W (wE v w):=by
 have hu (i):=Finset.mem_sdiff.mp (hs (hw.mem i))
 have he (i):=not_or.mp (mt bz.mpr (hu i).2)
 refine ⟨Fin.cases hv (fun i=>(hu i).1),Fin.cons_injective_iff.mpr
  ⟨fun ⟨i,hi⟩=>(he i).1 hi,hw.inj⟩,?_⟩
 intro i k
 refine Fin.cases ?_ (fun a=>?_) i
 ·exact Fin.cases (G.loopless.irrefl v) (fun j=>(he j).2) k
 exact Fin.cases (fun ay=>(he a).2 (SimpleGraph.Adj.symm ay)) (fun j=> hw.free a j) k
structure dQ (G:SimpleGraph V) (W:Finset V) (b:ℕ→ℝ)
  (p:Law (Fin j→ V)):Prop where
 clean:∀ w,0< p.aU w→ gD G W w
 cap:fQ p id b
structure yi (G:SimpleGraph V) (W:Finset V) (b:ℕ→ℝ) (r:ℝ)
  (p:Law (Fin j→ V)):Prop extends dQ G W b p where
 eq:∀ x∈ W,ip p x=r
omit [DecidableRel G.Adj] in
lemma dQ.eV {p:Law (Fin j→ V)} (hp:dQ G W b p) (hx:x∉W):
  ip p x=0:=by
 apply p.wI
 intro w hw ha
 obtain ⟨i,_,hi⟩:=Finset.mem_image.mp ha
 exact hx (hi ▸ (hp.clean w hw).mem i)
omit [DecidableRel G.Adj] in
lemma dQ.total {p:Law (Fin j→ V)} (hp:dQ G W b p):
  ∑ x∈ W,ip p x=j:=by
 unfold ip Law.az
 rw [← p.dT W (fun x w=> ax (i4 x w))]
 apply Eq.trans _ (p.bQ j)
 apply p.dS
 intro w hw
 have hc:=hp.clean w hw
 have hs:Finset.univ.image w⊆W:=by
  intro x hx
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
  exact hc.mem i
 rw [show∑x∈ W,ax (i4 x w)=((Finset.univ.image w).card:ℝ) from
  qB _ hs,Finset.card_image_of_injective _ hc.inj,Finset.card_univ,Fintype.card_fin]
omit [DecidableRel G.Adj] in
lemma dQ.mix {I:Type*} [Fintype I] {q:I→ Law (Fin j→ V)}
  (hq:∀ i,dQ G W b (q i)) (p:Law I):dQ G W b (p.mix q):=by
 refine ⟨?_,xL (fun i=>(hq i).cap)⟩
 intro w hw
 obtain ⟨i,_,hi⟩:=Law.vR hw
 exact (hq i).clean w hi
end Ks.am
namespace Ks.aD
open am aF
variable {V I:Type} [Fintype V] [Fintype I]
 {G:SimpleGraph V} [DecidableRel G.Adj] {R:SimpleGraph I}
 {X S:Finset V} {T:Finset I} {L:V→ Finset I} {r:V→ℕ}
 {x y:V} {m d h k D:ℕ} {a e:ℝ} {c:V→ Fin (d+1)}
def group (G:SimpleGraph V) [DecidableRel G.Adj] (X:Finset V) (x:V):=
 insert x (G.neighborFinset x∩X)
def bw (c:V→ Fin (d+1)) (σ:V→ Fin (D+1)) (x:V):=
 (σ x).val*(d+1)+(c x).val
omit [Fintype V] in
lemma km {σ:V→ Fin (D+1)} (h:σ y<σ x):
  bw c σ y< bw c σ x:=by
 have h₁:=Nat.mul_le_mul_right (d+1) (show (σ y).val+1≤(σ x).val from h)
 have:=(c y).isLt
 unfold bw
 rw [add_mul,one_mul] at h₁
 omega
omit [Fintype V] [DecidableRel G.Adj] in
lemma vl (c:V→ Fin (d+1)) (hc:∀ x y,G.Adj x y→ c x≠c y)
  (σ:V→ Fin (D+1)):
  (∀x,bw c σ x<(D+1)*(d+1))∧
  (∀x y,G.Adj x y→ bw c σ x≠bw c σ y):=by
 constructor
 ·intro x
  have:=(c x).isLt
  have h:=Nat.mul_le_mul_right (d+1) (σ x).isLt
  rw [Nat.succ_mul] at h
  unfold bw
  omega
 intro x y e he
 rcases lt_trichotomy (σ x) (σ y) with h|h|h
 ·exact (km (c:=c) h).ne he
 ·apply hc x y e
  unfold bw at he
  rw [h] at he
  exact Fin.ext (Nat.add_left_cancel he)
 exact (km (c:=c) h).ne he.symm
lemma wg (hd:G.maxDegree≤ d) (x:V):
  ((aL G x).biUnion (fun y=> aL G y)).card≤(d+1)^2:=by
 have h (y):(aL G y).card≤ d+1:=by
  rw [la]
  exact Nat.succ_le_succ ((G.degree_le_maxDegree _).trans hd)
 apply Finset.card_biUnion_le.trans
 exact (Finset.sum_le_sum (s:=aL G x) (fun y _=> h y)).trans
  (by rw [Finset.sum_const,smul_eq_mul,sq];exact Nat.mul_le_mul_right _ (h x))
lemma wf (h:y∉(aL G x).biUnion fun z=> aL G z):
  Disjoint (aL G x) (aL G y):=
 Finset.disjoint_left.mpr fun z hx hy=> h (Finset.mem_biUnion.mpr ⟨z,hx,ov.mp hy⟩)
lemma qL (σ:V→ Fin (D+1)) (c:V→ Fin (d+1))
  (hne:¬∃y∈ G.neighborFinset x,σ x=σ y):
  (br G X (bw c σ) x).card≤ dC (group G X x) σ x:=by
 apply Finset.card_le_card
 intro y hy
 obtain ⟨hy,e,ht⟩:=go.mp hy
 have hn:=(G.mem_neighborFinset _ _).mpr e
 refine Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hn,hy⟩),?_⟩
 rcases lt_trichotomy (σ y) (σ x) with h|h|h
 ·exact h
 ·exact False.elim (hne ⟨y,hn,h.symm⟩)
 exact False.elim (ht.not_ge (km (c:=c) h).le)
lemma o4 (G:SimpleGraph V) [DecidableRel G.Adj] (X:Finset V) (x:V)
  (c:V→ Fin (d+1)) (D m k:ℕ):
  cT (aL G x) (fun σ:V→ Fin (D+1)=> ax ((br G X (bw c σ) x).card*m< k)):=by
 intro σ τ he
 have h:br G X (bw c σ) x=br G X (bw c τ) x:=by
  ext y
  rw [go,go]
  by_cases e:G.Adj x y
  ·simp only [bw,he x (bz.mpr (Or.inl rfl)),he y (bz.mpr (Or.inr e))]
  simp [e]
 exact congrArg (fun S:Finset V=> ax (S.card*m< k)) h
end Ks.aD
namespace Ks.aD
open am aF
variable {V I:Type} [Fintype V] [Fintype I]
 {G:SimpleGraph V} [DecidableRel G.Adj] {R:SimpleGraph I}
 {X S:Finset V} {T:Finset I} {L:V→ Finset I} {r:V→ℕ}
 {x y:V} {m d h k D:ℕ} {a e:ℝ} {c:V→ Fin (d+1)}
lemma xW (hd:G.maxDegree≤ d) (D:ℕ) (x:V):
  (av (V→ Fin (D+1))).az (fun σ=>∃ y∈ G.neighborFinset x,σ x=σ y)
   ≤ d/((D:ℝ)+1):=by
 apply (Law.wG (av (V→ Fin (D+1))) (G.neighborFinset x) (fun y σ=>σ x=σ y)).trans
 rw [Finset.sum_congr rfl (fun y hy=> qb (Fin (D+1))
  ((G.mem_neighborFinset _ _).mp hy).ne),Finset.sum_const,nsmul_eq_mul,
  Fintype.card_fin,Nat.cast_add,Nat.cast_one,← mul_div_assoc,mul_one]
 exact div_le_div_of_nonneg_right
  (by exact_mod_cast ((G.degree_le_maxDegree x).trans hd:(G.neighborFinset x).card≤ d))
  (by positivity)
lemma vj (hd:G.maxDegree≤ d) (c:V→ Fin (d+1)) (D:ℕ)
  (hs:dw (group G X x).card m k a):
  a≤(av (V→ Fin (D+1))).avg (fun σ=>
   ax ((br G X (bw c σ) x).card*m< k))+d/((D:ℝ)+1):=by
 let p:=av (V→ Fin (D+1))
 let E:=fun (σ:V→ Fin (D+1))=>(br G X (bw c σ) x).card*m< k
 let F:=fun (σ:V→ Fin (D+1))=>∃ y∈ G.neighborFinset x,σ x=σ y
 apply (hs.pu (Fin (D+1)) (Finset.mem_insert_self x _)).trans
 apply le_trans _ ((p.wJ E F).trans (add_le_add_right (xW hd D x) (p.az E)))
 apply p.n6
 intro σ _ he
 by_cases hf:F σ
 ·exact Or.inr hf
 exact Or.inl (lt_of_le_of_lt (Nat.mul_le_mul_right _ (qL σ c hf)) he)
lemma wb (hd:G.maxDegree≤ d) (X:Finset V) (L:V→ Finset I)
  (D m:ℕ) (u:Finset I→ V→ℝ)
  (hu:∀ T x,x∈ X→ dw (group G X x).card m (T∩L x).card (u T x))
  (he:0≤ e) (hk:(2:ℝ)^Fintype.card I*(X.card*((d:ℝ)+1)^2)≤ e^2):
  ∃ r:V→ℕ,(∀x,r x<(D+1)*(d+1))∧
   (∀x y,G.Adj x y→ r x≠r y)∧
   ∀ T,∑ x∈ X,u T x≤
    ((fg G X r L m T).card:ℝ)+e+X.card*(d/((D:ℝ)+1)):=by
 obtain ⟨c,_⟩:=Equitable.jf
  (G:=G) (r:=d+1) (by omega) (fun v=> Nat.lt_succ_of_le ((G.degree_le_maxDegree v).trans hd))
 let f:=fun (T:Finset I) x (σ:V→ Fin (D+1))=>
  ax ((br G X (bw c σ) x).card*m<(T∩L x).card)
 obtain ⟨σ,hσ⟩:=nJ (Fin (D+1)) Finset.univ f
  (A:=X) (fun x _=> wg hd x) (fun _ _ _ _ h=> wf h)
  (fun _ _ x _=> o4 G X x c _ _ _)
  (fun _ _ _ _ _=>⟨fS _,jh _⟩) he
  (by simpa [Fintype.card_finset] using hk)
 obtain ⟨h₁,h₂⟩:=vl c (fun _ _ he=> c.valid he) σ
 refine ⟨_,h₁,h₂,fun T=>?_⟩
 have h₃:∑ x∈ X,f T x σ=((fg G X (bw c σ) L m T).card:ℝ):=ep _ _
 have h₄:=(abs_le.mp (hσ T (Finset.mem_univ _))).1
 have hh:∑ x∈ X,u T x≤∑ x∈ X,((av _).avg (f T x)+d/((D:ℝ)+1)):=
  Finset.sum_le_sum fun x hx=> vj hd c D (hu _ _ hx)
 rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hh
 rw [h₃] at h₄
 linarith only [hh,h₄]
end Ks.aD
namespace Ks.aD
open am aF
variable {V I:Type} [Fintype V] [Fintype I]
 {G:SimpleGraph V} [DecidableRel G.Adj] {R:SimpleGraph I}
 {X S:Finset V} {T:Finset I} {L:V→ Finset I} {r:V→ℕ}
 {x y:V} {m d h k D:ℕ} {a e:ℝ} {c:V→ Fin (d+1)}
omit [Fintype I] in
lemma lG (hr:∀ x∈ X,(G.neighborFinset x∩X).card*m<(T∩L x).card):
  fg G X r L m T=X:=by
 refine Finset.filter_true_of_mem fun x hx=>?_
 have hh:br G X r x⊆G.neighborFinset x∩X:=by
  intro y hy
  obtain ⟨hy,e,_⟩:=go.mp hy
  exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,hy⟩
 exact (Nat.mul_le_mul_right m (Finset.card_le_card hh)).trans_lt (hr _ hx)
lemma xN (a:I→ℝ) (b:ℝ) (hb:0≤ b)
  (h:∀ i,Fintype.card I*b< a i) (hT:∃ j,j∉T):
  ∑ i∈ T,(a i+b)<∑ i,a i:=by
 obtain ⟨j,hj⟩:=hT
 have hl:(T.card:ℝ)*b< a j:=(mul_le_mul_of_nonneg_right
  (Nat.cast_le.mpr (Finset.card_le_univ _)) hb).trans_lt (h j)
 have hh:∑ i∈ insert j T,a i≤∑ i,a i:=
  Finset.sum_le_univ_sum_of_nonneg fun i=>(mul_nonneg (Nat.cast_nonneg _) hb).trans (h i).le
 rw [Finset.sum_insert hj] at hh
 rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
 linarith
lemma wT [Nonempty I] (hd:G.maxDegree≤ d) (X:Finset V)
  (L:V→ Finset I) (D:ℕ) (target:I→ℝ)
  (hm:∀ i S,ae R i S≤ m) (hm':d*m< Fintype.card I)
  (hr:∀ T:Finset I,d*m< T.card→∀ x∈ X,
   (G.neighborFinset x∩X).card*m<(T∩L x).card)
  (ht:(X.card:ℝ)=∑ i,target i)
  (ht':∀ i,(Fintype.card I:ℝ)*cv (Fintype.card I) d ((D+1)*(d+1))< target i)
  (he:0≤ e) (hk:(2:ℝ)^Fintype.card I*(X.card*((d:ℝ)+1)^2)≤ e^2)
  (hc:∀ T:Finset I,T.Nonempty→ T.card≤ d*m→
   ∃ u:V→ℝ,(∀x∈ X,dw (group G X x).card m (T∩L x).card (u x))∧
    (∑i∈ T,target i)+(Fintype.card I:ℝ)*cv (Fintype.card I) d ((D+1)*(d+1))+
      e+X.card*(d/((D:ℝ)+1))<∑ x∈ X,u x):
  ∃ f:V→ I,(∀x∈ X,f x∈ L x)∧
   (∀x∈ X,∀ y∈ X,G.Adj x y→ R.Adj (f x) (f y))∧
   ∀ i,(aA X f {i}:ℝ)≤ target i+cv (Fintype.card I) d ((D+1)*(d+1)):=by
 let E:=cv (Fintype.card I) d ((D+1)*(d+1))
 have u (T:Finset I):∃ u:V→ℝ,
   (∀x∈ X,dw (group G X x).card m (T∩L x).card (u x))∧
    (T.Nonempty→ T.card≤ d*m→(∑i∈ T,target i)+(Fintype.card I:ℝ)*E+
      e+X.card*(d/((D:ℝ)+1))<∑ x∈ X,u x):=by
  by_cases h:T.Nonempty∧T.card≤ d*m
  ·obtain ⟨u,hu,hu'⟩:=hc T h.1 h.2
   exact ⟨u,hu,fun _ _=> hu'⟩
  exact ⟨fun _=>0,fun _ _=>⟨zero_le_one,fun j _=> by simp⟩,
   fun hn h'=>(h ⟨hn,h'⟩).elim⟩
 choose u hu hh using u
 obtain ⟨r,h₁,h₂,h₃⟩:=wb hd X L D m u hu he hk
 have hs:de G R X r L m ((D+1)*(d+1)):=by
  refine ⟨fun x _=> h₁ x,fun x _ y _=> h₂ x y,fun x hx=>?_,hm⟩
  have h:=(Finset.mem_filter.mp (show x∈ fg G X r L m Finset.univ by
   rw [lG (hr _ (by simpa using hm'))];exact hx)).2
  simpa using h
 refine o2 hs hd target ht.le fun T hn hj=>?_
 rcases le_or_gt T.card (d*m) with h|h
 ·have hl:=hh T hn h
  have h₄:=h₃ T
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  have h₅:=mul_le_mul_of_nonneg_right
   (Nat.cast_le (α:=ℝ) |>.mpr (Finset.card_le_univ T)) (Nat.cast_nonneg (α:=ℝ) E)
  unfold E at hl h₅
  linarith only [hl,h₄,h₅]
 rw [lG (hr T h),ht]
 exact xN target _ (by positivity) ht' hj
end Ks.aD
namespace Kb
open aD am aF
variable {V I:Type} [Fintype V] [Fintype I] {H:SimpleGraph V}
 {R:SimpleGraph I} {X S P Y:Finset V} {T B C:Finset I} {i:I}
 {d m k q j t r h:ℕ} {a b ε θ α δ:ℝ}
def cj (q m t:ℕ):ℝ:=
 if (q-1)*m< t then 1 else if t=0 then 0 else
  (max (t:ℝ) m)/(q*m:ℝ)
lemma wO (hq:0< q) (hm:0< m)
  (ht:t≤ q*m):
  (t:ℝ)≤ q*m*cj q m t:=by
 unfold cj
 split
 ·rw [mul_one];exact_mod_cast ht
 split
 ·subst t;simp
 rw [mul_div_cancel₀ _ (by positivity)]
 exact le_max_left _ _
lemma wN (hq:0< q) (hm:0< m) (ht:0< t):
  (m:ℝ)≤ q*m*cj q m t:=by
 unfold cj
 split
 ·rw [mul_one];exact_mod_cast Nat.le_mul_of_pos_left m hq
 simp only [Nat.ne_of_gt ht,↓reduceIte]
 rw [mul_div_cancel₀ _ (by positivity)]
 exact le_max_right _ _
lemma iF (hq:0< q) (hm:0< m) (t:ℕ):
  cj q m t∈ Set.Icc (0:ℝ) 1:=by
 unfold cj
 split
 ·exact ⟨zero_le_one,le_rfl⟩
 rename_i he
 split
 ·exact ⟨le_rfl,zero_le_one⟩
 refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
 rw [one_mul]
 have hh:=(le_of_not_gt he).trans (Nat.mul_le_mul_right m (Nat.sub_le q 1))
 exact max_le (by exact_mod_cast hh) (by exact_mod_cast Nat.le_mul_of_pos_left m hq)
lemma wS (hq:0< q) (hm:0< m) (t:ℕ):
  dw q m t (cj q m t):=by
 refine ⟨(iF hq hm t).2,fun j hj=>?_⟩
 unfold cj
 split
 ·rename_i h
  have hl:q-1< j:=lt_of_mul_lt_mul_right (h.trans_le hj) (Nat.zero_le _)
  rw [mul_one]
  exact_mod_cast (show q≤ j by omega)
 split
 ·simp
 rename_i ht
 have hp:0< j:=by by_contra! h; rw [show j=0 by omega,zero_mul] at hj; omega
 rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_left_comm (j:ℝ)]
 exact mul_le_mul_of_nonneg_left (max_le (by exact_mod_cast hj)
  (by exact_mod_cast Nat.le_mul_of_pos_left m hp)) (by positivity)
end Kb
namespace Kb
open aD am aF
variable {V I:Type} [Fintype V] {H:SimpleGraph V}
 {R:SimpleGraph I} {X S P Y:Finset V} {T B C:Finset I} {i:I}
 {d m k q j t r h:ℕ} {a b ε θ α δ:ℝ}
variable {Ω:Type} [Fintype Ω] {p:Law Ω} {L:Ω→ Finset I}
lemma x4 (T:Finset I)
  (hp:∀ i,a≤ p.az (fun ω=> i∈ L ω)):
  (T.card:ℝ)*a≤ p.avg (fun ω=>((T∩L ω).card:ℝ)):=by
 have hs:=Finset.sum_le_sum (s:=T) (fun i _=> hp i)
 rw [Finset.sum_const,nsmul_eq_mul] at hs
 apply hs.trans
 unfold Law.az
 rw [← p.dT T (fun i ω=> ax (i∈ L ω))]
 refine le_of_eq (p.dS (fun ω _=>?_))
 rw [ep]
 exact congrArg (fun Z:Finset I=>(Z.card:ℝ)) (by ext; simp)
lemma wM (hq:0< q) (hm:0< m) (ht:T.Nonempty) (hu:T.card≤ q*m)
  (hp:∀ i,a≤ p.az (fun ω=> i∈ L ω)):
  max (T.card:ℝ) m*a≤
   (q:ℝ)*m*p.avg (fun ω=> cj q m (T∩L ω).card):=by
 rcases le_total m T.card with h|h
 ·rw [max_eq_left (by exact_mod_cast h),← p.el]
  exact (x4 T hp).trans (p.b9 fun ω _=>
   wO hq hm ((Finset.card_le_card Finset.inter_subset_left).trans hu))
 rw [max_eq_right (by exact_mod_cast h)]
 obtain ⟨i,hi⟩:=ht
 apply (mul_le_mul_of_nonneg_left (hp i) (Nat.cast_nonneg (α:=ℝ) m)).trans
 apply le_trans _ (le_of_eq (p.el _ (fun ω=> cj q m (T∩L ω).card)))
 apply p.vC (fun ω=> mul_nonneg (by positivity) (iF hq hm _).1)
 intro ω hw
 exact wN hq hm (Finset.card_pos.mpr ⟨i,Finset.mem_inter.mpr ⟨hi,hw⟩⟩)
lemma wL (hq:0< q) (hm:0< m) (ht:T.Nonempty)
  (hh:h≤1) (hk:0< k)
  (hp:∀ i,1 - h*(m:ℝ)/k≤ p.az (fun ω=> i∈ L ω))
  (hz:∀ ω,T.card≤(T∩L ω).card+h*m):
  let z:=max (T.card:ℝ) m/k
  let v:=p.avg fun ω=> cj q m (T∩L ω).card
  v=1∨z*k≤(q:ℝ)*m*v+(h:ℝ)*m*z:=by
 intro z v
 rcases le_or_gt T.card (q*m) with hT|hT
 ·right
  have hh:=wM hq hm ht hT hp
  have he:z*k=max (T.card:ℝ) m:=div_mul_cancel₀ _ (by positivity)
  rw [← he] at hh
  have he':z*k*(1 - h*(m:ℝ)/k)=z*k - (h:ℝ)*m*z:=by field_simp
  rw [he'] at hh
  exact sub_le_iff_le_add.mp hh
 left
 refine (p.dS (g:=fun _=>1) (fun ω _=>?_)).trans (p.bQ 1)
 have hs:=hz ω
 have hl:=Nat.mul_le_mul_right m hh
 have hq':=Nat.sub_mul q 1 m
 have:=Nat.le_mul_of_pos_left m hq
 have he:(q-1)*m<(T∩L ω).card:=by omega
 simp [cj,he]
end Kb
namespace Kb
structure bb (d k m:ℕ) (δ:ℝ):Prop where
 degree:0< d
 pos:0< m
 upper:k≤(d+1)*m
 rate:0<δ
 small:δ≤1/2
 lower:((d:ℝ)+1)*m≤ k+δ*m
def bL (d:ℕ):=1/(2*((d:ℝ)+1)^2)
open aD am aF
variable {V I:Type} [Fintype V] [Fintype I] {H:SimpleGraph V}
 {R:SimpleGraph I} {X S P Y:Finset V} {T B C:Finset I} {i:I}
 {d m k q j t r h:ℕ} {a b ε θ α δ:ℝ}
variable {v z:ℝ}
lemma kA (d:ℕ):0< bL d:=by unfold bL;positivity
lemma bb.aP (c:bb d k m δ):
  (d:ℝ)*m+m/2≤ k:=by
 linarith only [c.lower,mul_le_mul_of_nonneg_right c.small (Nat.cast_nonneg (α:=ℝ) m)]
lemma bb.d1 (c:bb d k m δ):d*m< k:=by
 have h₀:0<(m:ℝ):=by exact_mod_cast c.pos
 exact_mod_cast (show (d:ℝ)*m< k by linarith only [c.aP,h₀])
lemma bb.aO (c:bb d k m δ):
  bL d*(2*((d:ℝ)+1))*k≤ m:=by
 have ht:(k:ℝ)≤(d+1:ℝ)*m:=by exact_mod_cast c.upper
 unfold bL
 field_simp
 linarith
lemma bb.oq (c:bb d k m δ) (ht:t≤ d*m)
  (hz:z=max (t:ℝ) m/k):
  z≤1∧(t:ℝ)/k≤ z∧2*((d:ℝ)+1)*z≥2∧(t:ℝ)/k+bL d≤1:=by
 have h:=c.d1
 have h₁:=Nat.le_mul_of_pos_left m c.degree
 have hk:0< k:=by omega
 have hm:(m:ℝ)≤ max (t:ℝ) m:=le_max_right _ _
 have hh:max (t:ℝ) m≤ k:=max_le (by exact_mod_cast (ht.trans h.le))
  (by exact_mod_cast (h₁.trans h.le))
 rw [hz]
 refine ⟨(div_le_one (by positivity:0<(k:ℝ))).mpr hh,
  div_le_div_of_nonneg_right (le_max_left _ _) (by positivity),?_,?_⟩
 ·rw [← mul_div_assoc,ge_iff_le,le_div_iff₀ (by positivity)]
  have ht:(k:ℝ)≤(d+1:ℝ)*m:=by exact_mod_cast c.upper
  linarith only [ht,mul_le_mul_of_nonneg_left hm (show 0≤(d:ℝ)+1 by positivity)]
 rw [← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
 have h₂:(t:ℝ)≤ d*(m:ℝ):=by exact_mod_cast ht
 linarith only [h₂,c.aP,c.aO,
  mul_nonneg (mul_nonneg (kA d).le (Nat.cast_nonneg (α:=ℝ) d))
   (Nat.cast_nonneg (α:=ℝ) k)]
lemma bb.xv (c:bb d k m δ) (ht:t≤ d*m)
  (hq:0< q) (hs:q+h≤ d+1) (hz:z=max (t:ℝ) m/k)
  (he:v=1∨z*k≤(q:ℝ)*m*v+(h:ℝ)*m*z):
  (t:ℝ)/k - δ≤ v∧(q+h≤ d→(t:ℝ)/k+bL d≤ v):=by
 obtain ⟨hu,hz',hl,hb⟩:=c.oq ht hz
 rcases he with rfl|he
 ·exact ⟨by linarith [c.rate],fun _=> hb⟩
 have hmp:=c.pos
 have hz₀:=(show 0≤(t:ℝ)/k by positivity).trans hz'
 have hq₀:(1:ℝ)≤ q:=by exact_mod_cast hq
 have h₀:(q:ℝ)+h≤ d+1:=by exact_mod_cast hs
 have h₁:=mul_le_mul_of_nonneg_right
  ((mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg (α:=ℝ) m)).trans c.lower) hz₀
 constructor
 ·have hδ:=c.rate
  apply (sub_le_sub hz' (le_refl δ)).trans
  apply le_of_mul_le_mul_left _ (show 0<(q:ℝ)*m by positivity)
  linarith only [h₁,he,mul_le_mul_of_nonneg_left
   (hu.trans hq₀) (show 0≤δ*m by positivity)]
 intro hh
 have h₂:(q:ℝ)+h≤ d:=by exact_mod_cast hh
 have h₃:=mul_le_mul_of_nonneg_right c.aP hz₀
 have h₄:=mul_le_mul_of_nonneg_right h₂ (show 0≤(m:ℝ)*z by positivity)
 have h₅:q*bL d≤ z/2:=by
  have h₆:(q:ℝ)≤ d+1:=by exact_mod_cast (show q≤ d+1 by omega)
  apply le_of_mul_le_mul_left _ (show 0<2*((d:ℝ)+1)^2 by positivity)
  have h₇:=mul_le_mul_of_nonneg_left hl (show 0≤((d:ℝ)+1) by positivity)
  have h₈:2*((d:ℝ)+1)^2*bL d=1:=by unfold bL;field_simp
  rw [mul_left_comm,h₈]
  linarith only [h₇,h₆]
 apply (add_le_add_left hz' _).trans
 apply le_of_mul_le_mul_left _ (show 0<(q:ℝ)*m by positivity)
 linarith only [he,h₃,h₄,mul_le_mul_of_nonneg_right h₅ (Nat.cast_nonneg (α:=ℝ) m)]
end Kb
namespace Ks
variable {V W:Type*} {H:SimpleGraph V} {F:SimpleGraph W}
def IsPacking (H:SimpleGraph V) (F:SimpleGraph W) (e:V≃ W):Prop:=
 ∀ x y,H.Adj x y→¬ F.Adj (e x) (e y)
def Packs (H:SimpleGraph V) (F:SimpleGraph W):Prop:=
 ∃ e:V≃ W,IsPacking H F e
def oy (H:SimpleGraph V) (F:SimpleGraph W) (S:Set V)
  (f:S ↪ W):Prop:=
 ∀ x y:S,H.Adj x.val y.val→¬ F.Adj (f x) (f y)
lemma IsPacking.restrict {e:V≃ W} (h:IsPacking H F e) (S:Set V):
  oy H F S ((Function.Embedding.subtype (·∈ S)).trans e.toEmbedding):=
 fun x y=> h x.val y.val
lemma Packs.symm (h:Packs H F):Packs F H:=by
 obtain ⟨e,he⟩:=h
 refine ⟨e.symm,fun u v huv hxy=> he _ _ hxy ?_⟩
 simpa only [Equiv.apply_symm_apply] using huv
lemma wh [Fintype V] [Fintype W]
  (hV:Fintype.card V=0) (hW:Fintype.card W=0):Packs H F:=by
 have:=Fintype.card_eq_zero_iff.mp hV
 exact ⟨Fintype.equivOfCardEq (hV.trans hW.symm),fun x=> isEmptyElim x⟩
end Ks
namespace Kp
variable {V W:Type*}
def d [Fintype V] [Fintype W] (H:SimpleGraph V) (F:SimpleGraph W)
  [DecidableRel H.Adj] [DecidableRel F.Adj]:ℕ:=
 min H.maxDegree F.maxDegree
def b [Fintype V] [Fintype W] (H:SimpleGraph V) (F:SimpleGraph W)
  [DecidableRel H.Adj] [DecidableRel F.Adj]:ℕ:=
 max H.maxDegree F.maxDegree
def delta (d:ℕ):ℝ:=
 (d:ℝ)^(-(1:ℝ)/100000)
def t (G:SimpleGraph V) (v:V):ℕ:=
 2*inducedEdges G (G.neighborSet v)
variable [Fintype V] (G:SimpleGraph V)
variable [DecidableRel G.Adj]
end Kp
namespace Kp

-- The bounded-degree packing statement, with a uniform order threshold.
def KimLiuAt (K n₀:ℕ):Prop:=
 ∀ n:ℕ,n₀≤ n→∀ (V W:Type) [Fintype V] [Fintype W],
  Fintype.card V=n→ Fintype.card W=n→
  ∀ (H:SimpleGraph V) (F:SimpleGraph W) [DecidableRel H.Adj] [DecidableRel F.Adj],
   d H F≤ K→(H.maxDegree+1)*(F.maxDegree+1)≤ n+1→ Packs H F
def KimLiu13:Prop:=∀ K:ℕ,∃ n₀:ℕ,KimLiuAt K n₀
end Kp
namespace Ks
open SimpleGraph
namespace SauerSpencer
variable {V W:Type*} [Fintype V] {G₁:SimpleGraph V} {G₂:SimpleGraph W}
 [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
variable (G₁ G₂) in
def dA (σ:V≃ W):Finset (V×V):=
 Finset.univ.filter fun p=> G₁.Adj p.1 p.2∧G₂.Adj (σ p.1) (σ p.2)
variable (G₁ G₂) in
def dy (σ:V≃ W) (u:V):Finset V:=
 Finset.univ.filter fun w=>∃ x,G₁.Adj u x∧G₂.Adj (σ x) (σ w)
variable (G₁ G₂) in
def dz (σ:V≃ W) (u:V):Finset V:=
 Finset.univ.filter fun w=>∃ y,G₁.Adj w y∧G₂.Adj (σ y) (σ u)
lemma gp {σ:V≃ W} {p:V×V}:
  p∈ dA G₁ G₂ σ↔G₁.Adj p.1 p.2∧G₂.Adj (σ p.1) (σ p.2):=by
 simp [dA]
lemma ko {σ:V≃ W} {u w:V}:
  w∈ dy G₁ G₂ σ u↔∃ x,G₁.Adj u x∧G₂.Adj (σ x) (σ w):=by
 simp [dy]
lemma kp {σ:V≃ W} {u w:V}:
  w∈ dz G₁ G₂ σ u↔∃ y,G₁.Adj w y∧G₂.Adj (σ y) (σ u):=by
 simp [dz]
variable [DecidableEq V]
lemma pf [Fintype W] (σ:V≃ W) (u:V):
  (dy G₁ G₂ σ u).card≤ G₁.maxDegree*G₂.maxDegree:=by
 calc
  (dy G₁ G₂ σ u).card
   ≤ ((G₁.neighborFinset u).biUnion fun x=>(G₂.neighborFinset (σ x)).image σ.symm).card:=by
    refine Finset.card_le_card fun w hw=>?_
    obtain ⟨x,hux,hx⟩:=ko.mp hw
    simp only [Finset.mem_biUnion,mem_neighborFinset,Finset.mem_image]
    exact ⟨x,hux,σ w,hx,by simp⟩
  _≤∑ x∈ G₁.neighborFinset u,((G₂.neighborFinset (σ x)).image σ.symm).card:=
    Finset.card_biUnion_le
  _≤∑ _x∈ G₁.neighborFinset u,G₂.maxDegree:=
    Finset.sum_le_sum fun x _=> Finset.card_image_le.trans (G₂.degree_le_maxDegree _)
  _=G₁.degree u*G₂.maxDegree:=by rw [Finset.sum_const,smul_eq_mul]; rfl
  _≤ G₁.maxDegree*G₂.maxDegree:=Nat.mul_le_mul_right _ (G₁.degree_le_maxDegree u)
lemma ph [Fintype W] (σ:V≃ W) (u:V):
  (dz G₁ G₂ σ u).card≤ G₁.maxDegree*G₂.maxDegree:=by
 calc
  (dz G₁ G₂ σ u).card
   ≤ (((G₂.neighborFinset (σ u)).image σ.symm).biUnion fun y=> G₁.neighborFinset y).card:=by
    refine Finset.card_le_card fun w hw=>?_
    obtain ⟨y,hwy,hy⟩:=kp.mp hw
    simp only [Finset.mem_biUnion,mem_neighborFinset,Finset.mem_image]
    exact ⟨y,⟨σ y,hy.symm,by simp⟩,hwy.symm⟩
  _≤∑ y∈(G₂.neighborFinset (σ u)).image σ.symm,(G₁.neighborFinset y).card:=
    Finset.card_biUnion_le
  _≤∑ _y∈(G₂.neighborFinset (σ u)).image σ.symm,G₁.maxDegree:=
    Finset.sum_le_sum fun y _=> G₁.degree_le_maxDegree y
  _=((G₂.neighborFinset (σ u)).image σ.symm).card*G₁.maxDegree:=by
    rw [Finset.sum_const,smul_eq_mul]
  _≤ G₂.maxDegree*G₁.maxDegree:=
    Nat.mul_le_mul_right _ (Finset.card_image_le.trans (G₂.degree_le_maxDegree _))
  _=G₁.maxDegree*G₂.maxDegree:=Nat.mul_comm _ _
lemma pI (σ:V≃ W) {u v w:V}
  (huv:(u,v)∈ dA G₁ G₂ σ) (hwv:w≠v)
  (hA:∀ x,G₁.Adj u x→¬G₂.Adj (σ x) (σ w))
  (hB:∀ y,G₁.Adj w y→¬G₂.Adj (σ y) (σ u)):
  dA G₁ G₂ ((Equiv.swap u w).trans σ) ⊂ dA G₁ G₂ σ:=by
 rw [gp] at huv
 have ai:dA G₁ G₂ ((Equiv.swap u w).trans σ)⊆dA G₁ G₂ σ:=by
  rintro ⟨x,y⟩ hp
  simp only [gp,Equiv.trans_apply] at hp ⊢
  obtain ⟨hxy,h2⟩:=hp
  refine ⟨hxy,?_⟩
  by_cases hxu:x=u
  ·subst hxu
   rw [Equiv.swap_apply_left] at h2
   by_cases hyw:y=w
   ·subst hyw
    rw [Equiv.swap_apply_right] at h2
    exact h2.symm
   ·rw [Equiv.swap_apply_of_ne_of_ne hxy.ne' hyw] at h2
    exact absurd h2.symm (hA y hxy)
  by_cases hxw:x=w
  ·subst hxw
   rw [Equiv.swap_apply_right] at h2
   by_cases hyu:y=u
   ·subst hyu
    rw [Equiv.swap_apply_left] at h2
    exact h2.symm
   ·rw [Equiv.swap_apply_of_ne_of_ne hyu hxy.ne'] at h2
    exact absurd h2.symm (hB y hxy)
  rw [Equiv.swap_apply_of_ne_of_ne hxu hxw] at h2
  by_cases hyu:y=u
  ·subst hyu
   rw [Equiv.swap_apply_left] at h2
   exact absurd h2 (hA x hxy.symm)
  by_cases hyw:y=w
  ·subst hyw
   rw [Equiv.swap_apply_right] at h2
   exact absurd h2 (hB x hxy.symm)
  rwa [Equiv.swap_apply_of_ne_of_ne hyu hyw] at h2
 refine (Finset.ssubset_iff_of_subset ai).2 ⟨(u,v),gp.mpr huv,?_⟩
 simp only [gp,Equiv.trans_apply]
 rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne huv.1.ne' hwv.symm]
 exact fun h=> hA v huv.1 h.2.symm
end SauerSpencer
open SauerSpencer
lemma sauer_spencer {V W:Type*} [Fintype V] [Fintype W]
  (G₁:SimpleGraph V) (G₂:SimpleGraph W) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
  (bv:Fintype.card V=Fintype.card W)
  (h:2*G₁.maxDegree*G₂.maxDegree< Fintype.card V):Packs G₁ G₂:=by
 classical
 have:Nonempty (V≃ W):=⟨Fintype.equivOfCardEq bv⟩
 obtain ⟨σ,-,bC⟩:=Finset.exists_min_image Finset.univ
  (fun σ:V≃ W=>(dA G₁ G₂ σ).card) Finset.univ_nonempty
 refine ⟨σ,fun u v huv h2=>?_⟩
 have hc:(u,v)∈ dA G₁ G₂ σ:=gp.mpr ⟨huv,h2⟩
 have huA:u∈ dy G₁ G₂ σ u:=ko.mpr ⟨v,huv,h2.symm⟩
 have huB:u∈ dz G₁ G₂ σ u:=kp.mpr ⟨v,huv,h2.symm⟩
 have bv:(insert v (dy G₁ G₂ σ u∪dz G₁ G₂ σ u)).card<
   (Finset.univ:Finset V).card:=by
  have hA:=pf (G₁:=G₁) (G₂:=G₂) σ u
  have hB:=ph (G₁:=G₁) (G₂:=G₂) σ u
  have hi:1≤(dy G₁ G₂ σ u∩dz G₁ G₂ σ u).card:=
   Finset.card_pos.mpr ⟨u,Finset.mem_inter.mpr ⟨huA,huB⟩⟩
  have hu:=Finset.card_union_add_card_inter (dy G₁ G₂ σ u) (dz G₁ G₂ σ u)
  have yM:=Finset.card_insert_le v (dy G₁ G₂ σ u∪dz G₁ G₂ σ u)
  rw [Finset.card_univ]
  rw [mul_assoc] at h
  generalize G₁.maxDegree*G₂.maxDegree=D at h hA hB
  omega
 obtain ⟨w,-,hw⟩:=Finset.exists_mem_notMem_of_card_lt_card bv
 simp only [Finset.mem_insert,Finset.mem_union,not_or] at hw
 obtain ⟨hwv,hwA,hwB⟩:=hw
 have hlt:=Finset.card_lt_card (pI σ hc hwv
  (fun x hx hx'=> hwA (ko.mpr ⟨x,hx,hx'⟩))
  (fun y hy hy'=> hwB (kp.mpr ⟨y,hy,hy'⟩)))
 exact absurd (bC _ (Finset.mem_univ _)) (not_le.mpr hlt)
end Ks
namespace Kb
def bU {W:Type} [Fintype W] (d n:ℕ) (G:SimpleGraph W) [DecidableRel G.Adj]:Prop:=
 ∀ y,n≤ G.degree y+(n+1)/(d+1)
def fK {V W:Type} (G:SimpleGraph W) (H:SimpleGraph V):Prop:=
 ∃ f:V→ W,Function.Injective f∧∀ x y,H.Adj x y→ G.Adj (f x) (f y)
def bE {V:Type} [Fintype V] (d:ℕ) (H:SimpleGraph V):Finset (Finset V):=
 Finset.univ.filter (H.IsNClique (d+1))
def aC {V:Type} [Fintype V] (d:ℕ) (H:SimpleGraph V):Finset V:=
 Finset.univ \ (bE d H).biUnion id
variable {V W:Type} [Fintype V] [Fintype W]
 {H:SimpleGraph V} {G:SimpleGraph W} [DecidableRel H.Adj] [DecidableRel G.Adj]
 {d n:ℕ}
lemma iz {C:Finset V}:C∈ bE d H↔H.IsClique C∧C.card=d+1:=by
 simp [bE,SimpleGraph.isNClique_iff]
omit [DecidableRel H.Adj] in
lemma gq {x:V}:x∈ aC d H↔∀ C∈ bE d H,x∉C:=by
 simp [aC]
lemma kF (h:H.maxDegree≤ d) {C:Finset V} (hc:C∈ bE d H)
  {x:V} (hx:x∈ C):C=insert x (H.neighborFinset x):=by
 obtain ⟨hcl,hs⟩:=iz.mp hc
 refine Finset.eq_of_subset_of_card_le (fun y hy=> Finset.mem_insert.mpr ?_) ?_
 ·by_cases he:y=x
  ·exact Or.inl he
  ·exact Or.inr ((H.mem_neighborFinset _ _).mpr (hcl hx hy (Ne.symm he)))
 ·rw [Finset.card_insert_of_notMem (H.notMem_neighborFinset_self x),
   SimpleGraph.card_neighborFinset_eq_degree,hs]
  exact Nat.succ_le_succ ((H.degree_le_maxDegree _).trans h)
lemma od (h:H.maxDegree≤ d):
  (↑(bE d H):Set (Finset V)).PairwiseDisjoint id:=by
 intro C hc D hd hne
 exact Finset.disjoint_left.mpr fun x hxc hxd=>
  hne ((kF h hc hxc).trans (kF h hd hxd).symm)
lemma oe (h:H.maxDegree≤ d) {C:Finset V} (hc:C∈ bE d H)
  {x y:V} (hx:x∈ C) (he:H.Adj x y):y∈ C:=by
 rw [kF h hc hx]
 exact Finset.mem_insert_of_mem ((H.mem_neighborFinset _ _).mpr he)
lemma xH (h:H.maxDegree≤ d):
  (d+1)*(bE d H).card+(aC d H).card=Fintype.card V:=by
 have hs:((bE d H).biUnion id).card=(d+1)*(bE d H).card:=by
  rw [Finset.card_biUnion (od h)]
  refine (Finset.sum_congr rfl (g:=fun _=> d+1) fun C hc=>(iz.mp hc).2).trans ?_
  rw [Finset.sum_const,smul_eq_mul,mul_comm]
 rw [← hs,add_comm,aC,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
  Finset.card_univ]
lemma lE (h:H.maxDegree≤ d) {x y:V} (hx:x∈ aC d H)
  (he:H.Adj x y):y∈ aC d H:=
 gq.mpr fun C hc hy=> gq.mp hx C hc (oe h hc hy he.symm)
lemma lF (h:H.maxDegree≤ d) {x:V} (hx:x∈ aC d H):
  H.degree x< d∨∃ y z,H.Adj x y∧H.Adj x z∧y≠z∧¬ H.Adj y z:=by
 by_cases hd:H.degree x< d
 ·exact Or.inl hd
 right
 by_contra hno
 apply gq.mp hx (insert x (H.neighborFinset x)) _ (Finset.mem_insert_self _ _)
 apply iz.mpr
 constructor
 ·intro y hy z hz hne
  simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe,H.mem_neighborFinset] at hy hz
  rcases hy with rfl | hy<;> rcases hz with rfl | hz
  ·exact (hne rfl).elim
  ·exact hz
  ·exact hy.symm
  ·exact Classical.byContradiction fun he=> hno ⟨y,z,hy,hz,hne,he⟩
 ·rw [Finset.card_insert_of_notMem (H.notMem_neighborFinset_self x),
   SimpleGraph.card_neighborFinset_eq_degree,le_antisymm ((H.degree_le_maxDegree _).trans h)
    (le_of_not_gt hd)]
omit [DecidableRel H.Adj] in
lemma pK (bv:Fintype.card V=Fintype.card W) (F:SimpleGraph W):
  fK Fᶜ H↔Packs H F:=by
 constructor
 ·rintro ⟨f,hf,ay⟩
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
   ⟨hf,bv⟩),fun x y hxy=>((F.compl_adj _ _).mp (ay x y hxy)).2⟩
 ·rintro ⟨e,he⟩
  exact ⟨e,e.injective,fun x y hxy=>
   (F.compl_adj _ _).mpr ⟨e.injective.ne hxy.ne,he x y hxy⟩⟩
lemma pX (hn:Fintype.card W=n)
  (h:(d+1)*(G.maxDegree+1)≤ n+1):bU d n Gᶜ:=by
 intro y
 have hlt:=SimpleGraph.degree_lt_card_verts (G:=G) y
 have tE:G.degree y+1≤(n+1)/(d+1):=
  (Nat.le_div_iff_mul_le (by omega:0< d+1)).mpr (by
   rw [mul_comm]
   exact le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (G.degree_le_maxDegree _))) h)
 rw [SimpleGraph.degree_compl]
 omega
end Kb
namespace Kb
def ab {V J:Type} [Fintype V] (c:V→ J) (i:J):Finset V:=
 Finset.univ.filter fun x=> c x=i
def ak {I:Type} (t:ℕ):Option I→ℕ
 | some _=>1
 | none=> t
def fN {V W I:Type} [Fintype V] [Fintype W] (c:W→ Option I)
  (t m N:ℕ) (l:V→ Option I):Prop:=
 ∀ i,ak t i=1→ min m (ab c i).card≤ N+(ab l i).card
variable {V W I:Type} [Fintype V] [Fintype W] [Fintype I] {H:SimpleGraph V}
 {G:SimpleGraph W} {d t n N:ℕ} {c:W→ Option I}
variable {J:Type}
lemma ar {f:V→ J} {i:J} {x:V}:
  x∈ ab f i↔f x=i:=by simp [ab]
lemma cn [Fintype J] (f:V→ J):
  ∑ i,(ab f i).card=Fintype.card V:=by
 simp only [ab,Finset.card_filter]
 rw [Finset.sum_comm]
 simp
lemma kB (t:ℕ):
  ∑ i:Option I,ak t i=Fintype.card I+t:=by
 rw [Fintype.sum_option]
 simp [ak,add_comm]
lemma xq {r:ℕ} (hr:0< r) (f:V→ Fin r)
  (he:∀ i j,(ab f i).card≤(ab f j).card+1)
  (hv:Fintype.card V+r*N=n)
  {j₀ j:Fin r} (hle:(ab f j₀).card≤(ab f j).card) (hne:j≠j₀):
  (n+1)/r≤ N+(ab f j).card:=by
 let a i:=(ab f i).card
 have hl:∑ i,(a i+(if i=j then 1 else 0)+(if i=j₀ then 1 else 0))
   ≤∑_:Fin r,(a j+1):=by
  apply Finset.sum_le_sum
  intro i _
  by_cases hi:i=j
  ·simp only [hi,hne,↓reduceIte,add_zero,le_refl]
  by_cases hk:i=j₀
  ·simpa only [hi,hk,Ne.symm hne,↓reduceIte,add_zero,Nat.add_le_add_iff_right] using hle
  simpa only [hi,hk,↓reduceIte,add_zero] using he i j
 simp only [a,Finset.sum_add_distrib,cn,Finset.sum_ite_eq',Finset.mem_univ,
  ↓reduceIte,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hl
 rw [mul_one] at hl
 apply Nat.le_of_lt_succ
 rw [Nat.div_lt_iff_lt_mul hr,mul_comm,Nat.succ_eq_add_one,add_assoc,mul_add,mul_add,mul_one]
 omega
lemma pv (ht:1≤ t) (hc:Fintype.card I+t=d+1)
  (hv:Fintype.card V+(d+1)*N=Fintype.card W) (c:W→ Option I)
  (f:V→ Fin (d+1)) (he:∀ i j,(ab f i).card≤(ab f j).card+1):
  ∃ e:Option I ↪ Fin (d+1),∀ i,ak t i=1→
   min ((Fintype.card W+1)/(d+1)) (ab c i).card≤ N+(ab f (e i)).card:=by
 obtain ⟨j₀,_,hj⟩:=Finset.exists_min_image Finset.univ
  (fun j=>(ab f j).card) Finset.univ_nonempty
 obtain ⟨u,_,hu⟩:=Finset.exists_min_image Finset.univ
  (fun i=>(ab c i).card) Finset.univ_nonempty
 let z:=if t=1 then u else none
 obtain ⟨a⟩:=Function.Embedding.nonempty_of_card_le
  (show Fintype.card (Option I)≤ Fintype.card (Fin (d+1)) by
   rw [Fintype.card_option,Fintype.card_fin]; omega)
 let e:=a.trans (Equiv.swap (a z) j₀).toEmbedding
 have hz:e z=j₀:=Equiv.swap_apply_left _ _
 refine ⟨e,fun i hi=>?_⟩
 by_cases h:i=z
 ·subst i
  have ht':t=1:=by
   by_contra hn
   simp [z,hn,ak] at hi
  rw [hz,show z=u by simp [z,ht']]
  have bC:=Finset.sum_le_sum (s:=Finset.univ) hu
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_option,smul_eq_mul,cn,
   show Fintype.card I+1=d+1 by omega] at bC
  have hs:Fintype.card V<(d+1)*((ab f j₀).card+1):=by
   have hs:=Finset.sum_lt_sum (s:=Finset.univ) (fun j _=> he j j₀)
    ⟨j₀,Finset.mem_univ _,Nat.lt_succ_self _⟩
   rwa [cn,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hs
  apply (min_le_right _ _).trans
  apply Nat.le_of_lt_succ
  apply lt_of_mul_lt_mul_left _ (by omega:0≤ d+1)
  rw [Nat.succ_eq_add_one,add_assoc,mul_add]
  omega
 ·exact (min_le_left _ _).trans
   (xq (by omega) f he hv (hj _ (Finset.mem_univ _))
    (fun hh=> h (e.injective (hh.trans hz.symm))))
end Kb
namespace Kb
def ef {V I:Type} (H:SimpleGraph V) (l:V→ Option I):Prop:=
 ∀ x y,H.Adj x y→∀ i,l x=some i→ l y≠some i
variable {V W I:Type} [Fintype V] [Fintype W] [Fintype I] {H:SimpleGraph V}
 {G:SimpleGraph W} {d t n N:ℕ} {c:W→ Option I}
lemma oS [DecidableRel H.Adj]
  (ht:1≤ t) (hc:Fintype.card I+t=d+1)
  (hv:Fintype.card V+(d+1)*N=Fintype.card W) (hd:∀ x,H.degree x≤ d)
  (c:W→ Option I):
  ∃ l:V→ Option I,fN c t ((Fintype.card W+1)/(d+1)) N l∧ef H l∧
   (t=1→∀ x y,H.Adj x y→ l x≠l y):=by
 obtain ⟨f,he⟩:=Equitable.jf (G:=H)
  (Nat.succ_pos d) (fun x=> Nat.lt_succ_of_le (hd x))
 have hex:∀ i j,(ab f i).card≤(ab f j).card+1:=by
  intro i j
  have h (a):ab f a=Equitable.aR f a:=by
   ext v
   exact ar.trans (Equitable.cI f a v).symm
  rw [h,h]
  exact he i j
 obtain ⟨e,hq⟩:=pv ht hc hv c f hex
 let g (i:Fin (d+1)):Option I:=
  if h:∃ j,e j=i then h.choose else none
 have hg (i):g (e i)=i:=by
  have h:∃ j,e j=e i:=⟨i,rfl⟩
  unfold g
  rw [dif_pos h]
  exact e.injective h.choose_spec
 have gs (i j) (h:g i=some j):e (some j)=i:=by
  unfold g at h
  split at h
  ·rename_i hx
   exact h ▸ hx.choose_spec
  ·contradiction
 refine ⟨fun x=> g (f x),fun i hi=> le_trans (hq i hi) (Nat.add_le_add_left ?_ _),
  fun x y hxy i h1 h2=> f.valid hxy ((gs _ _ h1).symm.trans (gs _ _ h2)),?_⟩
 ·exact Finset.card_le_card fun x hx=> ar.mpr
   ((congrArg g (ar.mp hx)).trans (hg _))
 ·intro ht' x y hxy h
  have hb:=(Fintype.bijective_iff_injective_and_card e).mpr
   ⟨e.injective,by rw [Fintype.card_option,Fintype.card_fin]; omega⟩
  obtain ⟨i,hi⟩:=hb.2 (f x)
  obtain ⟨j,hj⟩:=hb.2 (f y)
  change g (f x)=g (f y) at h
  rw [← hi,← hj,hg,hg] at h
  exact f.valid hxy (hi.symm.trans ((congrArg e h).trans hj))
lemma vE {l:V→ Option I} {m:ℕ}
  (ht:t≠1) (hq:fN c t m N l) (hp:ef H l):
  ∃ g:V→ Option I,fN c t m N g∧ef H g∧
   ∀ x,g x=none→∀ i,∃ y,H.Adj x y∧g y=some i:=by
 let L:=Finset.univ.filter fun g:V→ Option I=> fN c t m N g∧ef H g
 obtain ⟨g,hg,bC⟩:=Finset.exists_min_image L (fun g=>(ab g none).card)
  ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq,hp⟩⟩
 obtain ⟨hq',hp'⟩:=(Finset.mem_filter.mp hg).2
 refine ⟨g,hq',hp',?_⟩
 intro x hx i
 by_contra hno
 let k (y:V):=if y=x then some i else g y
 have hk:k∈ L:=by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
  ·intro j hj
   cases j with
   | none=> exact (ht hj).elim
   | some b=>
    apply (hq' _ hj).trans
    apply Nat.add_le_add_left
    refine Finset.card_le_card fun y hy=> ar.mpr ?_
    have h:=ar.mp hy
    have hne:y≠x:=fun he=> by subst y; simp [hx] at h
    simpa [k,hne] using h
  ·intro u v he j hu hv
   by_cases hux:u=x
   ·subst u
    simp [k] at hu
    simp [k,he.ne.symm] at hv
    exact hno ⟨v,he,hu.symm ▸ hv⟩
   by_cases hvx:v=x
   ·subst v
    simp [k] at hv
    simp [k,hux] at hu
    exact hno ⟨u,he.symm,hv.symm ▸ hu⟩
   exact hp' _ _ he j (by simpa [k,hux] using hu) (by simpa [k,hvx] using hv)
 apply (not_lt_of_ge (bC k hk)) (Finset.card_lt_card ?_)
 refine ⟨fun y hy=>?_,fun h=>?_⟩
 ·have hh:=ar.mp hy
  by_cases he:y=x
  ·simp [k,he] at hh
  exact ar.mpr (by simpa [k,he] using hh)
 ·have:=ar.mp (h (ar.mpr hx))
  simp [k] at this
lemma xG [DecidableRel H.Adj]
  (ht:1≤ t) (hc:Fintype.card I+t=d+1)
  (hv:Fintype.card V+(d+1)*N=Fintype.card W) (hd:∀ x,H.degree x≤ d)
  (c:W→ Option I):
  ∃ l:V→ Option I,fN c t ((Fintype.card W+1)/(d+1)) N l∧ef H l∧
   ∀ x,l x=none→((H.neighborFinset x).filter fun y=> l y=none).card< t:=by
 obtain ⟨l,hq,hp,h⟩:=oS ht hc hv hd c
 by_cases h₁:t=1
 ·refine ⟨l,hq,hp,fun x hx=>?_⟩
  have he:((H.neighborFinset x).filter fun y=> l y=none)=∅:=by
   apply Finset.eq_empty_of_forall_notMem
   intro y hy
   obtain ⟨ha,hb⟩:=Finset.mem_filter.mp hy
   exact h h₁ x y ((H.mem_neighborFinset _ _).mp ha) (hx.trans hb.symm)
  rw [he,Finset.card_empty]
  exact ht
 obtain ⟨g,htg,hpg,hg⟩:=vE h₁ hq hp
 refine ⟨g,htg,hpg,fun x hx=>?_⟩
 choose f hf hf' using hg x hx
 have hi:Function.Injective f:=fun i j hij=> Option.some.inj
  ((hf' i).symm.trans ((congrArg g hij).trans (hf' j)))
 have hl:(Finset.univ:Finset I).card≤
   ((H.neighborFinset x).filter fun y=>¬ g y=none).card:=by
  apply Finset.card_le_card_of_injOn f _ hi.injOn
  exact fun i _=> Finset.mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr (hf i),
   by simp [hf']⟩
 rw [Finset.card_univ] at hl
 have he:=Finset.card_filter_add_card_filter_not (s:=H.neighborFinset x)
  (fun y=> g y=none)
 rw [SimpleGraph.card_neighborFinset_eq_degree] at he
 have:=hd x
 omega
end Kb
namespace Kb
def gF (d n:ℕ) (test:ℕ→ Prop):Prop:=
 ∀ (V W:Type) [Fintype V] [Fintype W],
  Fintype.card V=n→ Fintype.card W=n→
  ∀ (H:SimpleGraph V) (G:SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj],
   H.maxDegree≤ d→ bU d n G→ test (aC d H).card→ fK G H

-- Split on the size of the flexible part after removing clique components.
def Few (d:ℕ):Prop:=
 ∃ μ:ℝ,0<μ∧μ≤1∧∃ n₀:ℕ,∀ n≥ n₀,
  gF d n (fun f=>(f:ℝ)≤μ*n)
def Many (d:ℕ):Prop:=
 ∀ μ:ℝ,0<μ→μ≤1→∃ n₀:ℕ,∀ n≥ n₀,
  gF d n (fun f=>μ*n≤(f:ℝ))
def Fixed (d:ℕ):Prop:=
 ∃ n₀:ℕ,∀ n≥ n₀,gF d n (fun _=> True)
variable {V W:Type} [Fintype V] [Fintype W]
 {H:SimpleGraph V} {G:SimpleGraph W} [DecidableRel H.Adj] [DecidableRel G.Adj]
 {d n:ℕ}
lemma qA (h₁:Few d) (h₂:Many d):Fixed d:=by
 obtain ⟨μ,hμ,hμ',a,ha⟩:=h₁
 obtain ⟨b,hb⟩:=h₂ μ hμ hμ'
 refine ⟨max a b,?_⟩
 intro n hn V W _ _ hv hw H G _ _ hd hg _
 rcases le_total ((aC d H).card:ℝ) (μ*n) with h | h
 ·exact ha n ((le_max_left _ _).trans hn) V W hv hw H G hd hg h
 ·exact hb n ((le_max_right _ _).trans hn) V W hv hw H G hd hg h
lemma pT (hv:Fintype.card V=n) (hw:Fintype.card W=n)
  (hd:H.maxDegree≤1) (h:(H.maxDegree+1)*(G.maxDegree+1)≤ n+1):Packs H G:=by
 rcases Nat.eq_zero_or_pos n with hn|hn
 ·exact wh (hv.trans hn) (hw.trans hn)
 apply sauer_spencer H G (hv.trans hw.symm)
 rw [hv]
 rcases Nat.eq_zero_or_pos H.maxDegree with h0|h0
 ·simpa [h0]
 ·rw [show H.maxDegree=1 by omega] at h ⊢
  omega
lemma pa {K:ℕ} (h:∀ t,2≤ t→ t≤ K→ Fixed t):
  ∃ n₀:ℕ,KimLiuAt K n₀:=by
 have hu:∃ a:ℕ,∀ t,2≤ t→ t≤ K→∀ n≥ a,gF t n (fun _=> True):=by
  induction K with
  | zero=> exact ⟨0,fun t ht ht'=> by omega⟩
  | succ k ih=>
   obtain ⟨a,ha⟩:=ih (fun t ht htk=> h t ht (Nat.le_succ_of_le htk))
   by_cases hk:2≤ k+1
   ·obtain ⟨b,hb⟩:=h _ hk le_rfl
    refine ⟨max a b,fun t ht htk n hn=>?_⟩
    rcases htk.eq_or_lt with rfl | hlt
    ·exact hb n ((le_max_right _ _).trans hn)
    ·exact ha t ht (Nat.le_of_lt_succ hlt) n ((le_max_left _ _).trans hn)
   ·exact ⟨0,fun t ht ht'=> by omega⟩
 obtain ⟨a,ha⟩:=hu
 have one (n:ℕ) (hn:a≤ n) (V W:Type) [Fintype V] [Fintype W]
   (hv:Fintype.card V=n) (hw:Fintype.card W=n)
   (H:SimpleGraph V) (F:SimpleGraph W) [DecidableRel H.Adj] [DecidableRel F.Adj]
   (hk:H.maxDegree≤ K) (hp:(H.maxDegree+1)*(F.maxDegree+1)≤ n+1):Packs H F:=by
  by_cases hd:H.maxDegree≤1
  ·exact pT hv hw hd hp
  apply (pK (hv.trans hw.symm) F).mp
  exact ha _ (by omega:2≤ H.maxDegree) hk n hn V W hv hw H Fᶜ le_rfl
   (pX hw hp) trivial
 refine ⟨a,?_⟩
 intro n hn V W _ _ hv hw H F _ _ hk hp
 rcases min_le_iff.mp hk with hk | hk
 ·exact one n hn V W hv hw H F hk hp
 ·exact (one n hn W V hw hv F H hk (by rwa [mul_comm])).symm
lemma kimLiu13_of_cases (h₁:∀ d,2≤ d→ Few d) (h₂:∀ d,2≤ d→ Many d):
  KimLiu13:=
 fun _=> pa fun d hd _=> qA (h₁ d hd) (h₂ d hd)
end Kb
namespace Kb
def bF {W:Type} (G:SimpleGraph W) (A:Finset W) (r N:ℕ):Prop:=
 ∃ Q:Finset (Finset W),Q.card=N∧
  (∀C∈ Q,C⊆A∧G.IsNClique r C)∧(Q:Set (Finset W)).PairwiseDisjoint id
variable {V W I:Type} [Fintype V] [Fintype W] [Fintype I] {H:SimpleGraph V}
 {G:SimpleGraph W} {d t n N:ℕ} {c:W→ Option I}
def i6 (d:ℕ) (H:SimpleGraph V):=H.induce (aC d H:Set V)
lemma ln [DecidableRel H.Adj] (hd:H.maxDegree≤ d) (x:↥(aC d H)):
  (i6 d H).degree x≤ d:=by
 unfold i6
 have hm:=SimpleGraph.degree_induce_of_neighborSet_subset (G:=H)
  (s:=(aC d H:Set V)) (v:=x) (fun _ h=> lE hd x.property h)
 convert hm.le.trans ((H.degree_le_maxDegree _).trans hd) using 2<;> rfl
lemma xa [DecidableRel H.Adj] (hd:H.maxDegree≤ d)
  (a:↥(aC d H)→ W) (ha:Function.Injective a)
  (he:∀ x y,(i6 d H).Adj x y→ G.Adj (a x) (a y))
  (hf:bF G (Finset.univ \ Finset.univ.image a) (d+1) (bE d H).card)
  : fK G H:=by
 obtain ⟨Q,hQ,hcl,a6⟩:=hf
 let e:↥(bE d H)≃↥Q:=Finset.equivOfCardEq hQ.symm
 let p (C:↥(bE d H)):↥C.val≃↥(e C).val:=
  Finset.equivOfCardEq ((iz.mp C.property).2.trans
   ((G.isNClique_iff.mp (hcl _ (e C).property).2).2.symm))
 have bh (x:V) (hx:x∉aC d H):∃ C:↥(bE d H),x∈ C.val:=by
  by_contra h
  exact hx (gq.mpr fun s hs hm=> h ⟨⟨s,hs⟩,hm⟩)
 let f (x:V):W:=if hx:x∈ aC d H then a ⟨x,hx⟩ else
  (p (bh x hx).choose ⟨x,(bh x hx).choose_spec⟩).val
 have fa (x:↥(aC d H)):f x=a x:=by simp [f,x.property]
 have fp (C:↥(bE d H)) (x:↥C.val):f x=(p C x).val:=by
  have hx:x.val∉aC d H:=fun h=> gq.mp h _ C.property x.property
  have hc:(bh x hx).choose=C:=by
   apply Subtype.ext
   by_contra hn
   exact Finset.disjoint_left.mp (od hd (bh x hx).choose.property C.property hn)
    (bh x hx).choose_spec x.property
  dsimp only [f]
  rw [dif_neg hx]
  have key (D:↥(bE d H)) (hD:x.val∈ D.val) (hDC:D=C):
    (p D ⟨x.val,hD⟩).val=(p C x).val:=by subst D; rfl
  exact key _ _ hc
 have inj (x y:V) (hxy:f x=f y):x=y:=by
  have eV (C:↥(bE d H)) (b:↥C.val) (z:↥(aC d H)):f z≠f b:=by
   rw [fa,fp C]
   intro h
   exact (Finset.mem_sdiff.mp ((hcl _ (e C).property).1 (p C b).property)).2
    (Finset.mem_image.mpr ⟨z,Finset.mem_univ _,h⟩)
  by_cases hx:x∈ aC d H
  ·by_cases hy:y∈ aC d H
   ·exact congrArg Subtype.val (ha ((fa ⟨x,hx⟩).symm.trans (hxy.trans (fa ⟨y,hy⟩))))
   ·obtain ⟨C,hC⟩:=bh y hy
    exact (eV C ⟨y,hC⟩ ⟨x,hx⟩ hxy).elim
  obtain ⟨C,hC⟩:=bh x hx
  by_cases hy:y∈ aC d H
  ·exact (eV C ⟨x,hC⟩ ⟨y,hy⟩ hxy.symm).elim
  obtain ⟨D,hD⟩:=bh y hy
  have h':=(fp C ⟨x,hC⟩).symm.trans (hxy.trans (fp D ⟨y,hD⟩))
  have hcd:C=D:=by
   by_contra hn
   exact Finset.disjoint_left.mp (a6 (e C).property (e D).property
    (fun h=> hn (e.injective (Subtype.ext h)))) (p C ⟨x,hC⟩).property
    (h'.symm ▸ (p D ⟨y,hD⟩).property)
  subst D
  exact congrArg Subtype.val ((p C).injective (Subtype.ext h'))
 refine ⟨f,fun {x y}=> inj x y,fun x y hxy=>?_⟩
 by_cases hx:x∈ aC d H
 ·have hy:=lE hd hx hxy
  rw [show f x=_ from fa ⟨x,hx⟩,show f y=_ from fa ⟨y,hy⟩]
  exact he _ _ hxy
 obtain ⟨C,hC⟩:=bh x hx
 have hD:=oe hd C.property hC hxy
 apply (G.isNClique_iff.mp (hcl _ (e C).property).2).1 _ _
  (fun h=> hxy.ne (inj x y h))
 ·exact (fp C ⟨x,hC⟩).symm ▸ (p C ⟨x,hC⟩).property
 ·exact (fp C ⟨y,hD⟩).symm ▸ (p C ⟨y,hD⟩).property
end Kb
namespace Kb
def kV {I W:Type} (c:W→ Option I) (t:ℕ) (U:Finset W):Option I→ Prop
 | none=>(U.filter fun y=> c y=none).card< t
 | some i=>∀ y∈ U,c y≠none∧c y≠some i
def iY {I W:Type} (G:SimpleGraph W) (c:W→ Option I) (d t h:ℕ):Prop:=
 ∀ (U A:Finset W) i,U.card≤ d→ A.card< h→ kV c t U i→
  ∃ w∉A,c w=i∧∀ v∈ U,G.Adj w v
variable {V W I:Type} [Fintype V] [Fintype W] [Fintype I] {H:SimpleGraph V}
 {G:SimpleGraph W} {d t n N:ℕ} {c:W→ Option I}
omit [Fintype V] [Fintype I] in
lemma vg {l:V→ Option I} {S:Finset V} (hs:S.Nonempty):
  ∃ x∈ S,l x=none∨∀ y∈ S,l y≠none:=by
 by_cases h:∃ x∈ S,l x=none
 ·obtain ⟨x,hx,hl⟩:=h
  exact ⟨x,hx,Or.inl hl⟩
 obtain ⟨x,hx⟩:=hs
 exact ⟨x,hx,Or.inr fun y hy he=> h ⟨y,hy,he⟩⟩
omit [Fintype W] [Fintype I] in
lemma pW [DecidableRel H.Adj] {l:V→ Option I}
  (hp:ef H l)
  (hr:∀ x,l x=none→((H.neighborFinset x).filter fun y=> l y=none).card< t)
  {S:Finset V} {x:V} (hx:l x=none∨∀ y∈ S,l y≠none)
  {f:V→ W} (h:∀ y∈ S,c (f y)=l y):
  kV c t ((H.neighborFinset x∩S).image f) (l x):=by
 cases hi:l x with
 | none=>
  refine lt_of_le_of_lt (le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f:=f)))
   (hr x hi)
  intro u hu
  obtain ⟨hu,he⟩:=Finset.mem_filter.mp hu
  obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hu
  obtain ⟨hn,hS⟩:=Finset.mem_inter.mp hy
  exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hn,(h y hS).symm.trans he⟩,rfl⟩
 | some i=>
  intro u hu
  obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hu
  obtain ⟨hn,hS⟩:=Finset.mem_inter.mp hy
  rw [h y hS]
  exact ⟨(hx.resolve_left (by simp [hi])) y hS,
   hp x y ((H.mem_neighborFinset _ _).mp hn) i hi⟩
omit [Fintype W] [Fintype I] in
lemma qu [Nonempty W] [DecidableRel H.Adj] {h:ℕ}
  (hg:iY G c d t h) (hd:∀ x,H.degree x≤ d) {l:V→ Option I}
  (hp:ef H l)
  (hr:∀ x,l x=none→((H.neighborFinset x).filter fun y=> l y=none).card< t)
  (Z:Finset W) (hz:Z.card+Fintype.card V≤ h) (S:Finset V):
  ∃ f:V→ W,Set.InjOn f S∧(∀x∈ S,f x∉Z)∧(∀x∈ S,c (f x)=l x)∧
   ∀ x∈ S,∀ y∈ S,H.Adj x y→ G.Adj (f x) (f y):=by
 induction S using Finset.strongInductionOn with
 | _ S ih=>
  rcases S.eq_empty_or_nonempty with h0 | hne
  ·subst S
   exact ⟨fun _=> Classical.arbitrary W,by simp⟩
  obtain ⟨x,hx,hxx⟩:=vg (l:=l) hne
  let T:=S.erase x
  obtain ⟨f,hf,dJ,hl,he⟩:=ih T (Finset.erase_ssubset hx)
  let U:=(H.neighborFinset x∩T).image f
  let A:=Z∪T.image f
  have hu:U.card≤ d:=Finset.card_image_le.trans ((Finset.card_le_card
   Finset.inter_subset_left).trans (hd x))
  have ha:A.card< h:=by
   have hl':T.card< Fintype.card V:=
    (Finset.card_lt_card (Finset.erase_ssubset hx)).trans_le (Finset.card_le_univ _)
   exact (Finset.card_union_le _ _).trans_lt ((Nat.add_lt_add_left
    (Finset.card_image_le.trans_lt hl') _).trans_le hz)
  have hu':=pW (c:=c) hp hr (x:=x)
   (hxx.imp_right (fun h y hy=> h y (Finset.mem_of_mem_erase hy))) hl
  obtain ⟨w,hw,hwc,hwe⟩:=hg U A (l x) hu ha hu'
  have hwz:w∉Z:=fun h=> hw (Finset.mem_union_left _ h)
  have hwt (y:V) (hy:y∈ T):w≠f y:=
   fun h=> hw (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y,hy,h.symm⟩))
  have had (y:V) (hy:y∈ T) (ha:H.Adj x y):G.Adj w (f y):=
   hwe (f y) (Finset.mem_image.mpr ⟨y,Finset.mem_inter.mpr
    ⟨(H.mem_neighborFinset _ _).mpr ha,hy⟩,rfl⟩)
  let g (y:V):=if y=x then w else f y
  have gt (y:V) (hy:y∈ T):g y=f y:=by simp [g,(Finset.mem_erase.mp hy).1]
  have gx:g x=w:=by simp [g]
  rw [show S=insert x T from (Finset.insert_erase hx).symm]
  refine ⟨g,?_,?_,?_,?_⟩
  ·intro u hu v hv huv
   rcases Finset.mem_insert.mp hu with rfl | hu<;>
    rcases Finset.mem_insert.mp hv with rfl | hv
   ·rfl
   ·rw [gx,gt _ hv] at huv
    exact (hwt _ hv huv).elim
   ·rw [gx,gt _ hu] at huv
    exact (hwt _ hu huv.symm).elim
   rw [gt _ hu,gt _ hv] at huv
   exact hf hu hv huv
  ·intro u hu
   rcases Finset.mem_insert.mp hu with rfl | hu
   ·rwa [gx]
   rw [gt _ hu]
   exact dJ u hu
  ·intro u hu
   rcases Finset.mem_insert.mp hu with rfl | hu
   ·rwa [gx]
   rw [gt _ hu]
   exact hl u hu
  ·intro u hu v hv huv
   rcases Finset.mem_insert.mp hu with rfl | hu<;>
    rcases Finset.mem_insert.mp hv with rfl | hv
   ·exact (huv.ne rfl).elim
   ·rw [gx,gt _ hv]
    exact had _ hv huv
   ·rw [gx,gt _ hu]
    exact (had _ hu huv.symm).symm
   rw [gt _ hu,gt _ hv]
   exact he u hu v hv huv
end Kb
namespace Kb
def ow {W I:Type} [Fintype W] [Fintype I] (d t h:ℕ) (μ:ℝ)
  (G:SimpleGraph W) (c:W→ Option I):Prop:=
 ∀ (N:ℕ) (f:Option I→ℕ),(d+1)*N+∑ i,f i=Fintype.card W→
  (↑(∑i,f i):ℝ)≤μ*Fintype.card W→
  (∀i,ak t i=1→
   min ((Fintype.card W+1)/(d+1)) (ab c i).card≤ N+f i)→
  ∃ Z:Finset W,Z.card+∑ i,f i≤ h∧
   ∀ D:Finset W,Disjoint D Z→(∀i,(D∩ab c i).card=f i)→
    bF G (Finset.univ \ D) (d+1) N
def iX {W:Type} [Fintype W] (d:ℕ) (μ:ℝ) (G:SimpleGraph W):Prop:=
 ∃ (I:Type) (_:Fintype I) (t h:ℕ) (c:W→ Option I),
  1≤ t∧Fintype.card I+t=d+1∧iY G c d t h∧ow d t h μ G c
def k1 (d:ℕ):Prop:=
 ∃ μ:ℝ,0<μ∧μ≤1∧∃ n₀:ℕ,∀ n≥ n₀,
  ∀ (W:Type) [Fintype W],Fintype.card W=n→
   ∀ (G:SimpleGraph W) [DecidableRel G.Adj],bU d n G→ iX d μ G
variable {V W I:Type} [Fintype V] [Fintype W] [Fintype I] {H:SimpleGraph V}
 {G:SimpleGraph W} {d t n N:ℕ} {c:W→ Option I}
omit [Fintype I] in
lemma v1 {l:V→ Option I} {a:V→ W} (ha:Function.Injective a)
  (he:∀ x,c (a x)=l x) (i:Option I):
  (Finset.univ.image a∩ab c i).card=(ab l i).card:=by
 have hid:Finset.univ.image a∩ab c i=(ab l i).image a:=by
  ext w
  constructor
  ·intro hw
   obtain ⟨hw,hc⟩:=Finset.mem_inter.mp hw
   obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hw
   exact Finset.mem_image.mpr ⟨x,ar.mpr ((he x).symm.trans (ar.mp hc)),rfl⟩
  ·intro hw
   obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hw
   exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x),
    ar.mpr ((he x).trans (ar.mp hx))⟩
 rw [hid,Finset.card_image_of_injective _ ha]
lemma iX.p6 [DecidableRel H.Adj] [Nonempty W] {μ:ℝ}
  (pg:iX d μ G) (t6:Fintype.card V=Fintype.card W)
  (hd:H.maxDegree≤ d) (hf:((aC d H).card:ℝ)≤μ*Fintype.card W):
  fK G H:=by
 obtain ⟨J,hJ,t,h,c,ht,hc,hg,hf'⟩:=pg
 have ho:Fintype.card ↥(aC d H)+(d+1)*(bE d H).card=Fintype.card W:=by
  rw [Fintype.card_coe,add_comm,xH hd,t6]
 obtain ⟨l,hq,hp,hr⟩:=xG ht hc ho (ln hd) c
 obtain ⟨Z,hz,tJ⟩:=hf' (bE d H).card (fun i=>(ab l i).card)
  (by rw [cn,add_comm,ho]) (by rwa [cn,Fintype.card_coe]) hq
 rw [cn] at hz
 obtain ⟨a,ha,dJ,hl,he⟩:=qu hg (ln hd) hp hr Z hz Finset.univ
 have hi:Function.Injective a:=fun _ _ hh=> ha (Finset.mem_univ _) (Finset.mem_univ _) hh
 refine xa hd a hi (fun x y=> he x (Finset.mem_univ _) y (Finset.mem_univ _))
  (tJ _ ?_ (v1 hi (fun x=> hl x (Finset.mem_univ _))))
 apply Finset.disjoint_left.mpr
 intro v hv
 obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hv
 exact dJ x hx
lemma qr (hp:k1 d):Few d:=by
 obtain ⟨μ,hm,hu,n₀,hp⟩:=hp
 refine ⟨μ,hm,hu,max 1 n₀,?_⟩
 intro n hn V W _ _ hv hw H G _ _ hd hg hf
 have:Nonempty W:=Fintype.card_pos_iff.mp (by omega)
 exact (hp n ((le_max_right _ _).trans hn) W hw G hg).p6 (hv.trans hw.symm) hd
  (by rwa [hw])
end Kb
namespace Kb
def bW {W:Type} (G:SimpleGraph W) [DecidableRel G.Adj] (m p:ℕ) (S:Finset W):=
 m≤ S.card+p∧∀ x∈ S,aq G x S≤ p
def bq {W:Type} (G:SimpleGraph W) [DecidableRel G.Adj] (m z:ℕ) (B:Finset W):=
 ∀ S⊆B,¬ bW G m z S
def aL {W:Type} [Fintype W] (G:SimpleGraph W) [DecidableRel G.Adj]
  (h:ℕ) (S:Finset W):=Finset.univ.filter (fun x=> aq G x S<4*h)
def ew {W:Type} [Fintype W] (G:SimpleGraph W) [DecidableRel G.Adj]
  (a:ℕ) (S:Finset W):=Finset.univ.filter (fun x=> x∉S∧a< ae G x S)
structure dc (d n m p a h z:ℕ):Prop where
 degree:2≤ d
 div:m=(n+1)/(d+1)
 tiny:1≤ p
 step:p≤ a
 dim:d+1≤ a
 cost:(d+1)*(n*(2*p))≤ a*a
 space:100*(d+1)*((d+1)*a)≤ h
 below:100*(d+1)*h≤ m
 gap:100*(d+1)*h≤ z
variable {W I:Type} [Fintype W] [Fintype I] {G:SimpleGraph W}
 [DecidableRel G.Adj] {x y:W} {U A B S T:Finset W} {c:W→ Option I}
 {d n r m p t a h z N k:ℕ}
lemma bU.b1 (hd:bU d (Fintype.card W) G)
  (hm:m=(Fintype.card W+1)/(d+1)) (x:W) (S:Finset W):ae G x S≤ m:=by
 apply (cL G x (Finset.subset_univ S)).trans
 have:=hd x
 have:=vP G x
 omega
omit [Fintype W] in
lemma bW.mono (hs:bW G m p S) (hle:p≤ a):bW G m a S:=
 ⟨hs.1.trans (Nat.add_le_add_left hle _),fun x hx=>(hs.2 x hx).trans hle⟩
lemma dc.chain (b:dc d n m p a h z):
  0< a∧p≤ a∧a≤ h∧100*(d+1)*a≤ h∧
  100*h≤ m∧100*h≤ z:=by
 have hp:1≤ d+1:=by omega
 have hs:=b.space
 have hc:=(Nat.mul_le_mul_left (100*(d+1)) (Nat.le_mul_of_pos_left a hp)).trans hs
 have he:100*h≤100*(d+1)*h:=Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hp)
 exact ⟨lt_of_lt_of_le (by decide:0<1) (b.tiny.trans b.step),b.step,
  (Nat.le_mul_of_pos_left _ (by omega)).trans hc,hc,he.trans b.below,he.trans b.gap⟩
lemma bz:x∈ aL G h S↔aq G x S<4*h:=by simp [aL]
lemma iy:x∈ ew G a S↔x∉S∧a< ae G x S:=by simp [ew]
omit [Fintype W] in
lemma bW.eV (hs:bW G m p S) (hd:∀ x U,ae G x U≤ m)
  (hx:x∈ S) (ht:Disjoint S T):ae G x T≤2*p:=by
 have:=(eU G x ht).le.trans (hd _ _)
 have:=hs.2 x hx
 have:=bj G x S
 have:=hs.1
 omega
lemma bW.ji (hs:bW G m p S) (hd:∀ x U,ae G x U≤ m)
  (b:dc d (Fintype.card W) m p a h z):(d+1)*(ew G a S).card≤ a:=by
 have a6:Disjoint S (ew G a S):=
  Finset.disjoint_left.mpr fun _ hx hu=>(iy.mp hu).1 hx
 have hb:=vL G (fun x hx=>(iy.mp hx).2.le)
  (fun y hy=> hs.eV hd hy a6)
 apply le_of_mul_le_mul_right _ b.chain.1
 rw [mul_assoc]
 exact (Nat.mul_le_mul_left _ (hb.trans
  (Nat.mul_le_mul_right _ (Finset.card_le_univ S)))).trans b.cost
lemma bW.yg (hs:bW G m p S) (hd:∀ x U,ae G x U≤ m)
  (b:dc d (Fintype.card W) m p a h z):
  S⊆aL G h S∧m≤(aL G h S).card+a∧(aL G h S).card≤ m+a∧
   (aL G h S \ S).card≤ a:=by
 obtain ⟨ha,hs₁,hs₂,_,hm,_⟩:=b.chain
 have hin:S⊆aL G h S:=fun x hx=>
  bz.mpr (lt_of_le_of_lt (hs.2 _ hx) (by omega))
 have mX:(aL G h S \ S)⊆ew G a S:=by
  intro x hx
  obtain ⟨hx,he⟩:=Finset.mem_sdiff.mp hx
  exact iy.mpr ⟨he,by have:=bz.mp hx; have:=bj G x S; have:=hs.1; omega⟩
 have hex:=(Finset.card_le_card mX).trans
  ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (hs.ji hd b))
 have hs':S.card≤ m+p:=by
  have hn:=hs.1
  obtain ⟨x,hx⟩:=Finset.card_pos.mp (show 0< S.card by omega)
  have:=bj G x S
  have:=hs.2 x hx
  have:=hd x S
  omega
 have:=Finset.card_sdiff_add_card_eq_card hin
 have:=hs.1
 refine ⟨hin,by omega,?_,hex⟩
 have he:S.card+(aL G h S \ S).card≤ m+a:=by
  have hb:=hs.ji hd b
  have:=b.degree
  have hle:=Nat.mul_le_mul (show 2≤ d+1 by omega) (Finset.card_le_card mX)
  have hx:2*p≤ a:=by
   have hn:a≤ Fintype.card W:=le_trans (by omega:a≤ S.card) (Finset.card_le_univ _)
   apply le_of_mul_le_mul_left _ ha
   exact (Nat.mul_le_mul_right _ hn).trans
    ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans b.cost)
  omega
 omega
end Kb
namespace Kb
def aJ {W I:Type} [Fintype W] (G:SimpleGraph W) [DecidableRel G.Adj]
  (c:W→ Option I) (a:ℕ):=
 Finset.univ.filter fun x=>∃ i,c x≠some i∧2*a< ae G x (ab c (some i))
structure ah {W I:Type} [Fintype W] [Fintype I]
  (G:SimpleGraph W) [DecidableRel G.Adj] (c:W→ Option I)
  (d t m p a h z:ℕ):Prop where
 aO:dc d (Fintype.card W) m p a h z
 last:0< t
 total:Fintype.card I+t=d+1
 b1:∀ x U,ae G x U≤ m
 lower:∀ i,m≤(ab c (some i)).card+a
 upper:∀ i,(ab c (some i)).card≤ m+a
 cross:∀ x i,c x=some i→∀ U,(∀y∈ U,c y≠some i)→ ae G x U≤5*h
 enter:∀ x i,c x≠some i→4*h≤ aq G x (ab c (some i))
 rare:(aJ G c a).card≤ a
 strong:2≤ t→ bq G m z (ab c none)
variable {W I:Type} [Fintype W] [Fintype I] {G:SimpleGraph W}
 [DecidableRel G.Adj] {x y:W} {U A B S T:Finset W} {c:W→ Option I}
 {d n r m p t a h z N k:ℕ}
omit [Fintype I] in
lemma kq:x∈ aJ G c a↔
  ∃ i,c x≠some i∧2*a< ae G x (ab c (some i)):=by simp [aJ]
lemma yh (b:dc d (Fintype.card W) m p a h z)
  (hd:∀ x U,ae G x U≤ m) (hs:bW G m p S) (ht:bW G m p T)
  (he:Disjoint S T):Disjoint (aL G h S) (aL G h T):=by
 apply Finset.disjoint_left.mpr
 intro x hx hy
 have:=(eU G x he).le.trans (hd _ _)
 have:=bj G x S
 have:=bj G x T
 have:=bz.mp hx
 have:=bz.mp hy
 have:=hs.1
 have:=ht.1
 obtain ⟨_,_,_,_,_,_⟩:=b.chain
 omega
omit [Fintype W] [Fintype I] in
lemma vx (A:I→ Finset W) (hd:∀ i j,i≠j→ Disjoint (A i) (A j)):
  ∃ c:W→ Option I,∀ x i,c x=some i↔x∈ A i:=by
 let c (x:W):=if h:∃ i,x∈ A i then some h.choose else none
 refine ⟨c,fun x i=>?_⟩
 unfold c
 split
 ·rename_i h
  simp only [Option.some.injEq]
  exact ⟨fun e=> e ▸ h.choose_spec,fun hx=> Classical.byContradiction fun hn=>
   Finset.disjoint_left.mp (hd _ _ hn) h.choose_spec hx⟩
 ·rename_i h
  exact iff_of_false (by simp) (fun hi=> h ⟨_,hi⟩)
lemma wK (b:dc d (Fintype.card W) m p a h z)
  (ht:0< t) (he:Fintype.card I+t=d+1) (hd:∀ x U,ae G x U≤ m)
  (L:I→ Finset W) (hs:∀ i,bW G m p (L i))
  (hp:∀ i j,i≠j→ Disjoint (L i) (L j))
  (hr:2≤ t→∀ U,(∀i,Disjoint U (L i))→¬ bW G m z U):
  ∃ c:W→ Option I,ah G c d t m p a h z:=by
 obtain ⟨c,hc⟩:=vx (fun i=> aL G h (L i))
  (fun i j hij=> yh b hd (hs i) (hs j) (hp i j hij))
 have cell_eq (i:I):ab c (some i)=aL G h (L i):=by
  ext x
  exact ar.trans (hc x i)
 have hb i:=(hs i).yg hd b
 have hin (i):L i⊆ab c (some i):=by rw [cell_eq]; exact (hb i).1
 refine ⟨c,b,ht,he,hd,?_,?_,?_,?_,?_,?_⟩
 ·intro i; rw [cell_eq]; exact (hb i).2.1
 ·intro i; rw [cell_eq]; exact (hb i).2.2.1
 ·intro x i hx U hu
  have hu':Disjoint (L i) U:=Finset.disjoint_left.mpr fun y hy he=>
   hu y he (ar.mp (hin i hy))
  have:=(eU G x hu').le.trans (hd _ _)
  have:=bz.mp ((hc x i).mp hx)
  have:=(hs i).1
  have:=bj G x (L i)
  obtain ⟨_,_,_,_⟩:=b.chain
  omega
 ·intro x i hx
  exact (le_of_not_gt fun hl=> hx ((hc x i).mpr (bz.mpr hl))).trans
   (j2 G x (hin i))
 ·have sub:aJ G c a⊆Finset.univ.biUnion (fun i=> ew G a (L i)):=by
   intro x hx
   obtain ⟨i,hi,hm⟩:=kq.mp hx
   refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,iy.mpr
    ⟨fun hy=> hi (ar.mp (hin i hy)),?_⟩⟩
   have:=j2 G x (hin i)
   have:=bj G x (ab c (some i))
   have:=bj G x (L i)
   have heq:=Finset.card_sdiff_add_card_eq_card (hin i)
   have kf:=(hb i).2.2.2
   rw [← cell_eq] at kf
   omega
  have bY:(d+1)*(∑i,(ew G a (L i)).card)≤ Fintype.card I*a:=by
   rw [Finset.mul_sum]
   simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(hs i).ji hd b)
  apply (Finset.card_le_card sub).trans
  apply Finset.card_biUnion_le.trans
  exact le_of_mul_le_mul_left (bY.trans (Nat.mul_le_mul_right _ (by omega))) (by omega)
 ·intro ht' U hu
  apply hr ht' U
  intro i
  exact Finset.disjoint_left.mpr fun y hy hl=> by
   have heq:=(ar.mp (hu hy)).symm.trans (ar.mp (hin i hl))
   contradiction
end Kb
namespace Kb
variable {d n k l b:ℕ}
lemma fc (hk:1≤ k) (hn:k≤ n):n≤2*k*(n/k):=by
 have h:=Nat.div_add_mod n k
 have hq:=Nat.mod_lt n hk
 have hu:k≤ k*(n/k):=Nat.le_mul_of_pos_right _
  ((Nat.le_div_iff_mul_le hk).mpr (by simpa using hn:1*k≤ n))
 rw [mul_assoc]
 omega
lemma kL (h:k*l≤ b) (hl:0< l):
  k*(n/b)≤ n/l:=by
 apply (Nat.le_div_iff_mul_le hl).mpr
 rw [mul_right_comm]
 exact (Nat.mul_le_mul_right _ h).trans (Nat.mul_div_le n b)
lemma pb (hd:2≤ d) (hk:0< k) (C:ℕ→ℕ):
  ∃ K≥ k,∀ n≥ K,∃ a h,
   dc d n ((n+1)/(d+1)) (n/K) a h (n/k)∧
   C (2*k)*h≤ n∧C (2*k)≤ n:=by
 let r:=d+1
 let B:=100*r*r+100*r*k+C (2*k)+1
 let A:=100*r*r*B+1
 let K:=2*r*(2*A)*(2*A)+A+r*A+k+C (2*k)
 refine ⟨K,by unfold K; omega,fun n hn=>⟨n/A,n/B,?_,?_,?_⟩⟩
 ·have ha:0< A:=Nat.succ_pos _
  have hb:0< B:=Nat.succ_pos _
  have hK:0< K:=by unfold K; omega
  have hn':A≤ n:=by unfold K at hn; omega
  refine ⟨hd,rfl,(Nat.le_div_iff_mul_le hK).mpr (by simpa using hn),?_,?_,?_,?_,?_,?_⟩
  ·exact Nat.div_le_div_left (by unfold K; omega) ha
  ·apply (Nat.le_div_iff_mul_le ha).mpr
   change r*A≤ n
   unfold K at hn
   omega
  ·have hx:2*r*(2*A)*(2*A)*(n/K)≤ n:=by
    exact (Nat.mul_le_mul_right _ (show 2*r*(2*A)*(2*A)≤ K by unfold K; omega)).trans
     (Nat.mul_div_le n K)
   have hy:=fc ha hn'
   have gf:2*r*(2*A)*(2*A)*(n/K)≤2*A*(n/A):=hx.trans hy
   have uf:2*r*(2*A)*(n/K)≤ n/A:=by
    apply le_of_mul_le_mul_left _ (show 0<2*A by omega)
    rw [← mul_assoc,mul_comm (2*A) (2*r*(2*A))]
    exact gf
   calc
    _≤ r*((2*A*(n/A))*(2*(n/K))):=
     Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hy)
    _=2*r*(2*A)*(n/K)*(n/A):=by ring
    _≤_:=Nat.mul_le_mul_right _ uf
  ·rw [← mul_assoc]
   exact kL (show 100*r*r*B≤ A by unfold A; omega) hb
  ·exact le_trans (kL (show 100*r*r≤ B by unfold B; omega) (Nat.succ_pos d))
    (Nat.div_le_div_right (Nat.le_succ _))
  ·exact kL (show 100*r*k≤ B by unfold B; omega) hk
 ·exact (Nat.mul_le_mul_right _ (show C (2*k)≤ B by unfold B; omega)).trans
   (Nat.mul_div_le n B)
 ·unfold K at hn; omega
end Kb
namespace Kb
def e1 {W:Type} [Fintype W] (G:SimpleGraph W) [DecidableRel G.Adj]
  (d K:ℕ) (C:ℕ→ℕ):Prop:=
 ∃ (I:Type) (_:Fintype I) (c:W→ Option I) (t p a h z Z:ℕ),
  ah G c d t ((Fintype.card W+1)/(d+1)) p a h z∧Fintype.card W/K≤ p∧
  0< Z∧Z≤2*K∧Fintype.card W≤ Z*z∧C Z*h≤ Fintype.card W∧C Z≤ Fintype.card W
variable {W I:Type} [Fintype W] [Fintype I] {G:SimpleGraph W}
 [DecidableRel G.Adj] {x y:W} {U A B S T:Finset W} {c:W→ Option I}
 {d n r m p t a h z N k:ℕ}
lemma e1.mono {K:ℕ} {C:ℕ→ℕ} (ex:e1 G d k C) (hk:0< k) (h:k≤ K):
  e1 G d K C:=by
 obtain ⟨J,iJ,l,b,P,q,u,v,Z,hs,ht,hz,hk',hn,he,hc⟩:=ex
 exact ⟨J,iJ,l,b,P,q,u,v,Z,hs,(Nat.div_le_div_left h hk).trans ht,hz,by omega,hn,he,hc⟩
def iZ (d t k:ℕ) (C:ℕ→ℕ):Prop:=
 ∀ (W I:Type) [Fintype W] [Fintype I],k≤ Fintype.card W→
  Fintype.card I+t=d+1→∀ (G:SimpleGraph W) [DecidableRel G.Adj],
  bU d (Fintype.card W) G→∀ L:I→ Finset W,
  (∀i,bW G ((Fintype.card W+1)/(d+1)) (Fintype.card W/k) (L i))→
  (∀i j,i≠j→ Disjoint (L i) (L j))→ e1 G d k C
lemma nR (hd:2≤ d) (ht:0< t) (hk:0< k) {C:ℕ→ℕ}
  (ih:2≤ t→ iZ d (t-1) k C):∃ K>0,iZ d t K C:=by
 obtain ⟨K,hkK,hK⟩:=pb hd hk C
 refine ⟨K,by omega,?_⟩
 intro V J _ _ hn he H _ hH L hs a6
 obtain ⟨a,h,hb,hc,hc'⟩:=hK _ hn
 by_cases hr:2≤ t→∀ U,(∀i,Disjoint U (L i))→
   ¬ bW H ((Fintype.card V+1)/(d+1)) (Fintype.card V/k) U
 ·obtain ⟨c,hc₁⟩:=wK hb ht he (hH.b1 rfl) L hs a6 hr
  exact ⟨J,inferInstance,c,t,_,a,h,_,2*k,hc₁,le_rfl,by omega,by omega,
   fc hk (by omega),hc,hc'⟩
 push Not at hr
 obtain ⟨ht',U,hU,hsp⟩:=hr
 let L':Option J→ Finset V:=fun j=> j.elim U L
 refine e1.mono (ih ht' V (Option J) (by omega)
  (by rw [Fintype.card_option]; omega) H hH L' ?_ ?_) hk hkK
 ·rintro (_ | j)
  ·exact hsp
  ·exact (hs j).mono (Nat.div_le_div_left hkK hk)
 rintro (_ | i) (_ | j) hne
 ·exact (hne rfl).elim
 ·exact hU j
 ·exact (hU i).symm
 ·exact a6 i j fun hh=> hne (congrArg some hh)
lemma xJ (hd:2≤ d) (C:ℕ→ℕ) (t:ℕ):
  0< t→∃ K>0,iZ d t K C:=by
 induction t with
 | zero=> omega
 | succ t ih=>
  intro ht
  by_cases h:t=0
  ·subst t
   exact nR hd ht (k:=1) (by omega) (fun h=> by omega)
  obtain ⟨k,hk,hs⟩:=ih (by omega)
  exact nR hd ht hk (fun _=> hs)
lemma qm (hd:2≤ d) (C:ℕ→ℕ):
  ∃ K>0,∀ (W:Type) [Fintype W],K≤ Fintype.card W→
   ∀ (G:SimpleGraph W) [DecidableRel G.Adj],bU d (Fintype.card W) G→
    e1 G d K C:=by
 obtain ⟨K,hK,hs⟩:=xJ hd C (d+1) (Nat.succ_pos d)
 refine ⟨K,hK,?_⟩
 intro V _ hn H _ hH
 exact hs V Empty hn (by simp) H hH (fun _=>∅) (fun i=> nomatch i)
  (fun i=> nomatch i)
end Kb
namespace Kb
variable {W I:Type} [Fintype W] [Fintype I] {G:SimpleGraph W}
 [DecidableRel G.Adj] {x y:W} {U A B S T:Finset W} {c:W→ Option I}
 {d n r m p t a h z N k:ℕ}
lemma dc.order (b:dc d n m p a h z):
  (d+1)*m≤ n+1∧n+1<(d+1)*(m+1):=by
 rw [b.div]
 exact ⟨Nat.mul_div_le _ _,(by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos d)).mp (Nat.lt_succ_self _))⟩
variable (P:ah G c d t m p a h z)
include P
lemma ah.ck:
  1≤ h∧1≤ a∧d+1≤ a∧d+1≤ h∧100*a≤ h∧100*(d+1)*a≤ h∧
   100*h≤ m∧100*h≤ z:=by
 obtain ⟨ha,_,has,hb,hm,hz⟩:=P.aO.chain
 have:=P.aO.dim
 have hs:=(Nat.mul_le_mul_right a (Nat.le_mul_of_pos_right 100 (Nat.succ_pos d))).trans hb
 exact ⟨by omega,ha,by omega,by omega,hs,hb,hm,hz⟩
lemma ah.gO:(d+1)*a+1≤ h:=by
 have hu:=P.aO.chain.2.2.2.1
 rw [mul_assoc] at hu
 have:0<(d+1)*a:=Nat.mul_pos (Nat.succ_pos d) P.aO.chain.1
 omega
lemma ah.kl:t*m≤(ab c none).card+h:=by
 have bY:=Finset.sum_le_sum (s:=Finset.univ) fun i _=> P.upper i
 rw [Finset.sum_const,smul_eq_mul,Finset.card_univ,mul_add] at bY
 have he:=cn c
 rw [Fintype.sum_option] at he
 have hle:=P.aO.order.1
 rw [← P.total,add_mul] at hle
 have hsz:=Nat.mul_le_mul_right a (show Fintype.card I≤ d+1 by have:=P.total; omega)
 have:=P.gO
 omega
lemma ah.vf:(ab c none).card≤ t*m+2*h:=by
 have bY:=Finset.sum_le_sum (s:=Finset.univ) fun i _=> P.lower i
 rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,Finset.sum_const,
  smul_eq_mul,Finset.card_univ] at bY
 have he:=cn c
 rw [Fintype.sum_option] at he
 have hle:=P.aO.order.2
 rw [mul_add,mul_one,← P.total,add_mul] at hle
 have hsz:=Nat.mul_le_mul_right a (show Fintype.card I≤ d+1 by have:=P.total; omega)
 have:=P.gO
 have:=P.total
 have:=P.ck.2.2.2.1
 omega
omit [Fintype I] P in
lemma lH (hx:x∉aJ G c a) {i:I} (hi:c x≠some i):
  ae G x (ab c (some i))≤2*a:=
 le_of_not_gt fun he=> hx (kq.mpr ⟨i,hi,he⟩)
lemma ah.qe (hx:x∈ aJ G c a):
  ae G x (ab c none)+a≤ m:=by
 obtain ⟨i,_,hi⟩:=kq.mp hx
 have hd:Disjoint (ab c none) (ab c (some i)):=by
  refine Finset.disjoint_left.mpr fun y hy hz=>?_
  have:=(ar.mp hy).symm.trans (ar.mp hz)
  contradiction
 have:=(eU G x hd).le.trans (P.b1 _ _)
 omega
lemma ah.n4 (hx:c x≠none):
  ae G x (ab c none)≤5*h:=by
 cases he:c x with
 | none=> exact (hx he).elim
 | some i=> exact P.cross x i he _ fun y hy=> by simp [ar.mp hy]
lemma ah.nY {i:I} (hx:c x≠some i)
  (he:c x≠none∨x∉aJ G c a):ae G x (ab c (some i))≤5*h:=by
 rcases he with he | he
 ·cases hj:c x with
  | none=> exact (he hj).elim
  | some j=>
   exact P.cross _ j hj _ fun y hy he=> hx (hj.trans (he.symm.trans (ar.mp hy)))
 ·have:=lH he hx
  have:=P.aO.chain.2.2.1
  omega
end Kb
namespace Kb
def dx {W I:Type} [Fintype W] (G:SimpleGraph W) [DecidableRel G.Adj]
  (c:W→ Option I) (a:ℕ) (U:Finset W):Prop:=
 ∀ x∈ U,c x=none→ x∈ aJ G c a→
  ∀ y∈ U,y∈ aJ G c a→ y=x
variable {W I:Type} [Fintype W] [Fintype I] {G:SimpleGraph W}
 [DecidableRel G.Adj] {x y:W} {U A B S T:Finset W} {c:W→ Option I}
 {d n r m p t a h z N k:ℕ}
variable (P:ah G c d t m p a h z)
include P
lemma ah.lk (hu:U.card≤ d+1)
  (ht:(U.filter fun x=> c x=none).card< t):
  2*h<(aM G U (ab c none)).card:=by
 have hh:∑ x∈ U,ae G x (ab c none)≤
   ∑ x∈ U,(5*h+if c x=none then m else 0):=by
  refine Finset.sum_le_sum fun x _=>?_
  split
  ·exact (P.b1 _ _).trans (Nat.le_add_left _ _)
  ·rename_i h
   exact (P.n4 h).trans (Nat.le_add_right _ _)
 rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
  smul_eq_mul,smul_eq_mul] at hh
 have hx:=(i5 G U (ab c none)).trans (Nat.add_le_add_left hh _)
 have hl:=P.kl
 have le:=Nat.mul_le_mul_right m (show (U.filter fun x=> c x=none).card+1≤ t from ht)
 rw [add_mul,one_mul] at le
 have bn:=P.aO.below
 have hz:=Nat.mul_le_mul_right (5*h) hu
 rw [mul_left_comm (d+1)] at hz
 rw [mul_assoc] at bn
 have hh':h≤(d+1)*h:=Nat.le_mul_of_pos_left _ (Nat.succ_pos d)
 have:=P.ck.1
 omega
lemma ah.ll {i:I} (hu:U.card≤ d+1)
  (dJ:∀ x∈ U,c x≠some i) (hs:dx G c a U):
  2*h<(aM G U (ab c (some i))).card:=by
 have hl:=P.lower i
 obtain ⟨hh,ha,_,_,ha',h₁,_,_⟩:=P.ck
 by_cases hb:∃ x∈ U,c x=none∧x∈ aJ G c a
 ·obtain ⟨x,hx,hcx,he⟩:=hb
  have hlo:=P.enter x i (dJ _ hx)
  have hb:∀ y∈ U.erase x,ae G y (ab c (some i))≤2*a:=by
   intro y hy
   obtain ⟨hne,hy⟩:=Finset.mem_erase.mp hy
   exact lH (fun hw=> hne (hs _ hx hcx he _ hy hw)) (dJ _ hy)
  have hw:=Finset.sum_le_sum hb
  rw [Finset.sum_const,smul_eq_mul] at hw
  have hv:=i5 G U (ab c (some i))
  rw [← Finset.add_sum_erase _ _ hx] at hv
  have:=bj G x (ab c (some i))
  have ht:=hw.trans (Nat.mul_le_mul_right (2*a) (Finset.card_erase_le.trans hu))
  rw [mul_left_comm (d+1)] at ht
  rw [mul_assoc] at h₁
  omega
 ·have hm:=cz G (U:=U) (S:=ab c (some i)) (m:=5*h)
   (fun x hx=> P.nY (dJ _ hx) (or_iff_not_imp_left.mpr
    (fun hn he=> hb ⟨x,hx,not_not.mp hn,he⟩)))
  have bn:=P.aO.below
  have hz:=Nat.mul_le_mul_right (5*h) hu
  rw [mul_left_comm (d+1)] at hz
  rw [mul_assoc] at bn
  have hh':h≤(d+1)*h:=Nat.le_mul_of_pos_left _ (Nat.succ_pos d)
  omega
lemma ah.ev {i:Option I} (ha:A.card≤ h)
  (hu:2*h<(aM G U (ab c i)).card):
  ∃ x∉A,c x=i∧x∉aJ G c a∧∀ y∈ U,G.Adj x y:=by
 have hs:=(Finset.card_union_le A (aJ G c a)).trans (Nat.add_le_add ha P.rare)
 have:=P.aO.chain.2.2.1
 obtain ⟨x,hx,hx'⟩:=Finset.exists_mem_notMem_of_card_lt_card
  (hs.trans_lt (show h+a<(aM G U (ab c i)).card by omega))
 obtain ⟨h₁,h₂⟩:=aT.mp hx
 rw [Finset.mem_union,not_or] at hx'
 exact ⟨x,hx'.1,ar.mp h₁,hx'.2,h₂⟩
lemma ah.aP:iY G c d t h:=by
 intro U A i hu ha hi
 have hc:2*h<(aM G U (ab c i)).card:=by
  cases i with
  | none=> exact P.lk (Nat.le_succ_of_le hu) hi
  | some i=>
   exact P.ll (Nat.le_succ_of_le hu) (fun x hx=>(hi x hx).2)
    (fun x hx h=>((hi x hx).1 h).elim)
 obtain ⟨x,hx,he,_,hs⟩:=P.ev ha.le hc
 exact ⟨x,hx,he,hs⟩
end Kb
namespace Kb
def aj {W I:Type} (c:W→ Option I) (U:Finset W) (i:Option I):=
 (U.filter fun y=> c y=i).card
variable {W I:Type} [Fintype W] [Fintype I] {G:SimpleGraph W}
 [DecidableRel G.Adj] {x y:W} {U A B S T:Finset W} {c:W→ Option I}
 {d n r m p t a h z N k:ℕ}
omit [Fintype I] in
lemma cH (c:W→ Option I) (U:Finset W) (i:Option I):
  aj c U i=(U∩ab c i).card:=by
 rw [ab,Finset.inter_filter,Finset.inter_univ,aj]
 congr 2
omit [Fintype W] in
lemma eQ (c:W→ Option I) (U:Finset W):
  ∑ i,aj c U i=U.card:=by
 simp only [aj,Finset.card_filter]
 rw [Finset.sum_comm]
 simp
omit [Fintype W] [Fintype I] in
lemma vq (c:W→ Option I) (hs:U⊆S) (i):aj c U i≤ aj c S i:=
 Finset.card_le_card (Finset.filter_subset_filter _ hs)
omit [Fintype W] [Fintype I] in
lemma iu (c:W→ Option I) (hx:x∉U) (i):
  aj c (insert x U) i=aj c U i+if c x=i then 1 else 0:=by
 unfold aj
 rw [Finset.filter_insert]
 split
 ·exact Finset.card_insert_of_notMem (fun h=> hx (Finset.mem_filter.mp h).1)
 ·simp
omit [Fintype W] [Fintype I] in
lemma nI {i:Option I} (hx:x∈ S) (h:c x=i):0< aj c S i:=
 Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,h⟩⟩
omit [Fintype I] in
lemma dx.gV (hs:dx G c a U) (he:∀ x∈ S,x∈ aJ G c a→ x∈ U):
  dx G c a S:=
 fun x hx h h' y hy h''=> hs x (he x hx h') h h' y (he y hy h'') h''
variable (P:ah G c d t m p a h z)
include P
lemma ah.eo {b:Option I→ℕ}
  (hb:∑ i,b i≤ d+1) (ha:A.card≤ h)
  (hcl:G.IsClique U) (hs:dx G c a U)
  (hl:∀ i,aj c U i≤ b i) (hf:∀ i,b i≤ ak t i∨aj c U i=b i):
  ∃ T:Finset W,U⊆T∧G.IsClique T∧
   (∀x∈ T,x∈ U∨x∉A∧x∉aJ G c a)∧∀ i,aj c T i=b i:=by
 let L:=Finset.univ.filter fun T:Finset W=> U⊆T∧G.IsClique T∧
  (∀x∈ T,x∈ U∨x∉A∧x∉aJ G c a)∧∀ i,aj c T i≤ b i
 have hu:U∈ L:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.Subset.refl _,
  hcl,fun _ hx=> Or.inl hx,hl⟩
 obtain ⟨T,hT,bk⟩:=Finset.exists_max_image L Finset.card ⟨U,hu⟩
 obtain ⟨hu',g9,aW,ht⟩:=(Finset.mem_filter.mp hT).2
 refine ⟨T,hu',g9,aW,fun i=> le_antisymm (ht i) (le_of_not_gt fun hlt=>?_)⟩
 have hi:=(hf i).resolve_right (fun e=>
  hlt.not_ge (e ▸ vq c hu' i))
 have bv:T.card≤ d+1:=(eQ c T).symm.le.trans
  ((Finset.sum_le_sum (s:=Finset.univ) (fun i _=> ht i)).trans hb)
 have tL:2*h<(aM G T (ab c i)).card:=by
  have hq:=hlt.trans_le hi
  cases i with
  | none=> exact P.lk bv hq
  | some j=>
   have hz:aj c T (some j)<1:=hq
   exact P.ll bv (fun x hx e=> hz.not_ge (nI hx e))
    (hs.gV fun x hx he=>(aW x hx).resolve_right (fun h=> h.2 he))
 obtain ⟨x,hx,hcx,tN,ay⟩:=P.ev ha tL
 have hxt:x∉T:=fun ht=>(ay x ht).ne rfl
 have hn:insert x T∈ L:=by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu'.trans (Finset.subset_insert _ _),
   ?_,?_,?_⟩
  ·rw [Finset.coe_insert]
   exact g9.insert fun y hy _=> ay y hy
  ·intro y hy
   rcases Finset.mem_insert.mp hy with rfl|hy
   ·exact Or.inr ⟨hx,tN⟩
   exact aW y hy
  ·intro j
   rw [iu c hxt,hcx]
   split
   ·rename_i he; subst j; exact hlt
   ·simpa using ht j
 have hm:=bk _ hn
 rw [Finset.card_insert_of_notMem hxt] at hm
 omega
end Kb
namespace Kb
variable {W I:Type} [Fintype W] [Fintype I] {G:SimpleGraph W}
 [DecidableRel G.Adj] {x y:W} {U A B S T:Finset W} {c:W→ Option I}
 {d n r m p t a h z N k:ℕ}
omit [Fintype W] in
lemma bq.ce (hr:bq G m z B) (hs:S⊆B) (hm:m≤ S.card+z):
  ∃ x∈ S,∃ y∈ S,G.Adj x y:=by
 by_contra hc
 apply hr S hs
 refine ⟨hm,fun x hx=>?_⟩
 have he:S.filter (G.Adj x)=∅:=Finset.eq_empty_of_forall_notMem fun y hy=>
  hc ⟨x,hx,y,(Finset.mem_filter.mp hy).1,(Finset.mem_filter.mp hy).2⟩
 simp [aq,he]
omit [Fintype W] in
lemma bq.inherit (hr:bq G m z B) (hs:S⊆B) {m' z':ℕ}
  (hz:z'≤ z) (hm:m+z'≤ m'+z):bq G m' z' S:=by
 intro U hu h
 exact hr U (hu.trans hs) ⟨by have:=h.1; omega,fun x hx=>(h.2 x hx).trans hz⟩
variable (P:ah G c d t m p a h z)
include P
lemma ah.ve (ha:A.card≤ h) (hk:k≤ t):
  ∃ T:Finset W,G.IsNClique k T∧
   ∀ x∈ T,c x=none∧x∉A∧x∉aJ G c a:=by
 let b (i:Option I):=if i=none then k else 0
 have he:∑ i,b i=k:=by simp [b]
 have hs:dx G c a ∅:=fun _ hx=>(Finset.notMem_empty _ hx).elim
 obtain ⟨T,_,ht,hx,hl⟩:=P.eo (b:=b)
  (by rw [he]; have:=P.total; omega) ha (by simp) hs
  (by simp [aj]) (by rintro (_ | i)<;> simp [b,ak,hk])
 refine ⟨T,G.isNClique_iff.mpr ⟨ht,?_⟩,fun x h=>⟨?_,(hx x h).resolve_left
  (Finset.notMem_empty _)⟩⟩
 ·rw [← eQ c T]
  exact (Finset.sum_congr rfl fun i _=> hl i).trans he
 have hp:=nI (c:=c) h rfl
 rw [hl] at hp
 by_contra hn
 simp [b,hn] at hp
lemma ah.xP (ha:A.card≤ h) (ht:2≤ t):
  ∃ T:Finset W,G.IsNClique (t+1) T∧
   ∀ x∈ T,c x=none∧x∉A∧x∉aJ G c a:=by
 obtain ⟨T,hcl,hT⟩:=P.ve ha (Nat.sub_le t 1)
 obtain ⟨hc,he⟩:=G.isNClique_iff.mp hcl
 let B:=ab c none
 let S:=aM G T B \ (A∪aJ G c a)
 have hs:m≤ S.card+z:=by
  have hl:t*m≤ B.card+h:=P.kl
  have h₁:=cz G (U:=T) (S:=B) (m:=m) (fun x _=> P.b1 x B)
  have h₂:=Finset.card_sdiff_add_card_inter (aM G T B) (A∪aJ G c a)
  have h₃:=(Finset.card_le_card
   (show aM G T B∩(A∪aJ G c a)⊆_ from Finset.inter_subset_right)).trans
   ((Finset.card_union_le _ _).trans (Nat.add_le_add ha P.rare))
  have ht':t*m=T.card*m+m:=by
   have:t=T.card+1:=by omega
   rw [this,add_mul,one_mul]
  have:=P.aO.chain.2.2.1
  have:=P.aO.chain.2.2.2.2.2
  unfold S
  omega
 obtain ⟨x,hx,y,hy,hxy⟩:=(P.strong ht).ce (S:=S)
  (fun _ hu=>(aT.mp (Finset.mem_sdiff.mp hu).1).1) hs
 have good (x:W) (hx:x∈ S):c x=none∧x∉A∧x∉aJ G c a:=by
  obtain ⟨hin,dJ⟩:=Finset.mem_sdiff.mp hx
  exact ⟨ar.mp (aT.mp hin).1,not_or.mp (dJ ∘ Finset.mem_union.mpr)⟩
 have ad (x:W) (hx:x∈ S):∀ y∈ T,G.Adj x y:=
  (aT.mp (Finset.mem_sdiff.mp hx).1).2
 have hn (x:W) (hx:x∈ S):x∉T:=fun h=>(ad x hx x h).ne rfl
 refine ⟨insert x (insert y T),G.isNClique_iff.mpr ⟨?_,?_⟩,?_⟩
 ·rw [Finset.coe_insert,Finset.coe_insert]
  apply (hc.insert fun z hz _=> ad y hy z hz).insert
  intro z hz _
  rcases hz with rfl|hz
  ·exact hxy
  exact ad x hx z hz
 ·rw [Finset.card_insert_of_notMem (by simp [hxy.ne,hn x hx]),
   Finset.card_insert_of_notMem (hn y hy)]
  omega
 ·intro w hw
  simp only [Finset.mem_insert] at hw
  rcases hw with rfl|rfl|hw
  ·exact good _ hx
  ·exact good _ hy
  exact hT w hw
end Kb
namespace Kb
structure cl {W I:Type} [Fintype W] [Fintype I] (c:W→ Option I)
  (d t m p N:ℕ) (f:Option I→ℕ):Prop where
 order:(d+1)*N+∑ i,f i=Fintype.card W
 small:∑ i,f i≤ p
 demand:∀ i,ak t i=1→ min m (ab c i).card≤ N+f i
def oC {W I:Type} [Fintype W] [Fintype I] (G:SimpleGraph W)
  (c:W→ Option I) (d h N:ℕ) (f:Option I→ℕ):Prop:=
 ∃ Z:Finset W,Z.card+∑ i,f i≤ h∧
  ∀ D:Finset W,Disjoint D Z→(∀i,aj c D i=f i)→
   bF G (Finset.univ \ D) (d+1) N
def iU (d:ℕ):Prop:=
 ∀ Z:ℕ,0< Z→∃ C:ℕ,
  ∀ (W I:Type) [Fintype W] [Fintype I]
   (G:SimpleGraph W) [DecidableRel G.Adj] (c:W→ Option I) (t m p a h z:ℕ),
   ah G c d t m p a h z→ Fintype.card W≤ Z*z→ C*h≤ Fintype.card W→
   ∀ (N:ℕ) (f:Option I→ℕ),cl c d t m p N f→ oC G c d h N f
variable {W I:Type} [Fintype W] [Fintype I] {G:SimpleGraph W}
 [DecidableRel G.Adj] {x y:W} {U A B S T:Finset W} {c:W→ Option I}
 {d n r m p t a h z N k:ℕ}
lemma wo (hd:2≤ d) (jZ:iU d):
  k1 d:=by
 choose C hc using jZ
 let B (Z:ℕ):=if hz:0< Z then C Z hz else 0
 obtain ⟨K,hk,he⟩:=qm hd B
 have hk':(1:ℝ)≤ K:=by exact_mod_cast (show 1≤ K from hk)
 have hk₀:0<(K:ℝ):=by exact_mod_cast hk
 refine ⟨1/K,one_div_pos.mpr hk₀,(div_le_one hk₀).mpr hk',K,?_⟩
 intro n hn V _ hv H _ hh
 subst n
 obtain ⟨J,hJ,l,b,q,u,v,z,Z,pg,hq,hz,_,hs,hb,_⟩:=he V hn H hh
 have uc:C Z hz*v≤ Fintype.card V:=by simpa [B,hz] using hb
 refine ⟨J,hJ,b,v,l,pg.last,pg.total,pg.aP,?_⟩
 intro M f h₁ h₂ h₃
 have hf:∑ i,f i≤ q:=by
  apply le_trans _ hq
  apply (Nat.le_div_iff_mul_le hk).mpr
  rw [div_mul_eq_mul_div,one_mul] at h₂
  exact_mod_cast (le_div_iff₀ hk₀).mp h₂
 obtain ⟨A,hA,h⟩:=hc Z hz V J H l b _ q u v z pg hs uc M f ⟨h₁,hf,h₃⟩
 exact ⟨A,hA,fun D hD heq=> h D hD fun i=>(cH _ _ _).trans (heq i)⟩
lemma qp (hd:2≤ d) (jZ:iU d):Few d:=
 qr (wo hd jZ)
end Kb
namespace Ks.b3
open SimpleGraph
variable {V:Type*} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj]
 {u:Set V} {d:ℕ}
abbrev a8 (G:SimpleGraph V) (u:Set V):=((⊤:G.Subgraph).deleteVerts u).coe
omit [Fintype V] [DecidableRel G.Adj] in
lemma kE {x y:((⊤:G.Subgraph).deleteVerts u).verts}:
  (a8 G u).Adj x y↔G.Adj x.val y.val:=by
 rw [a8,Subgraph.coe_adj,Subgraph.deleteVerts_adj]
 exact ⟨fun h=> Subgraph.top_adj.mp h.2.2.2.2,fun h=>
  ⟨x.property.1,x.property.2,y.property.1,y.property.2,Subgraph.top_adj.mpr h⟩⟩
omit [DecidableRel G.Adj] in
lemma oa (G:SimpleGraph V) (u:Set V):
  u.ncard+Nat.card ↥((⊤:G.Subgraph).deleteVerts u).verts=Fintype.card V:=by
 have h:((⊤:G.Subgraph).deleteVerts u).verts=uᶜ:=by
  ext x
  exact ⟨fun h=> h.2,fun h=>⟨Set.mem_univ x,h⟩⟩
 rw [h,Nat.card_coe_set_eq,Set.ncard_add_ncard_compl,Nat.card_eq_fintype_card]
omit [DecidableRel G.Adj] in
lemma ob (he:Even (Fintype.card V)) (h:G.IsTutteViolator u):
  u.ncard+2≤(a8 G u).oddComponents.ncard:=by
 have ho:=(a8 G u).odd_ncard_oddComponents
 have hh:=oa G u
 have ht:u.ncard<(a8 G u).oddComponents.ncard:=h
 rw [Nat.odd_iff,Nat.odd_iff] at ho
 rw [Nat.even_iff] at he
 omega
omit [Fintype V] [DecidableRel G.Adj] in
lemma wc (G:SimpleGraph V) (u:Set V):
  ∃ S:Set V,S.ncard=(a8 G u).oddComponents.ncard∧G.IsIndepSet S:=by
 let T:=(a8 G u).oddComponents
 let f:↥((⊤:G.Subgraph).deleteVerts u).verts→ V:=Subtype.val
 refine ⟨f '' (Quot.out '' T),(Set.ncard_image_of_injective _
  (show Function.Injective f from Subtype.val_injective)).trans
  (ConnectedComponent.Represents.image_out T).ncard_eq,?_⟩
 rintro _ ⟨_,⟨a,_,rfl⟩,rfl⟩ _ ⟨_,⟨b,_,rfl⟩,rfl⟩ hn hab
 have he:=ConnectedComponent.sound (kE.mpr (show
  G.Adj (Quot.out a).val (Quot.out b).val from hab)).reachable
 have h1:(a8 G u).connectedComponentMk (Quot.out a)=a:=Quot.out_eq a
 have h2:(a8 G u).connectedComponentMk (Quot.out b)=b:=Quot.out_eq b
 rw [h1,h2] at he
 exact hn (by rw [he])
lemma lm (hd:∀ x,d≤ G.degree x) (c:(a8 G u).ConnectedComponent):
  d+1≤ u.ncard+c.supp.ncard:=by
 obtain ⟨x,hx⟩:=c.nonempty_supp
 let f:↥((⊤:G.Subgraph).deleteVerts u).verts→ V:=Subtype.val
 have hin:insert x.val (G.neighborSet x.val)⊆u∪f '' c.supp:=by
  intro y hy
  rcases hy with h|h
  ·subst y
   exact Or.inr ⟨x,hx,rfl⟩
  by_cases hu:y∈ u
  ·exact Or.inl hu
  exact Or.inr ⟨⟨y,Set.mem_univ y,hu⟩,c.mem_supp_of_adj_mem_supp hx (kE.mpr h),rfl⟩
 have h:=(Set.ncard_le_ncard hin).trans (Set.ncard_union_le _ _)
 rw [Set.ncard_image_of_injective _ (show Function.Injective f from Subtype.val_injective),
  Set.ncard_insert_of_notMem (show x.val∉G.neighborSet x.val from G.notMem_neighborSet_self),← Nat.card_coe_set_eq,
  Nat.card_eq_fintype_card,card_neighborSet_eq_degree] at h
 exact (Nat.add_le_add_right (hd x.val) 1).trans h
omit [DecidableRel G.Adj] in
lemma pG (G:SimpleGraph V) (hd:∀ c∈ G.oddComponents,d≤ c.supp.ncard):
  G.oddComponents.ncard*d≤ Nat.card V:=by
 let F:=G.oddComponents.toFinset
 let A:=fun c:G.ConnectedComponent=> c.supp.toFinset
 have hp:(F:Set G.ConnectedComponent).PairwiseDisjoint A:=by
  intro c _ b _ hne
  exact Finset.disjoint_left.mpr fun x hx hy=>
   Set.disjoint_left.mp (G.pairwise_disjoint_supp_connectedComponent hne)
    (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy)
 calc
  _=∑ _c∈ F,d:=by
   simp [F,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  _≤∑ c∈ F,(A c).card:=by
   refine Finset.sum_le_sum fun c hc=>?_
   simpa [A,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card] using
    hd c (Set.mem_toFinset.mp hc)
  _≤_:=by
   rw [← Finset.card_biUnion hp,Nat.card_eq_fintype_card]
   exact Finset.card_le_univ _
lemma p9 (he:Even (Fintype.card V)) (hn:Fintype.card V≤3*d)
  (hd:∀ x,d≤ G.degree x) (ha:∀ S:Set V,G.IsIndepSet S→ S.ncard≤ d)
  (h:G.IsTutteViolator u):u=∅:=by
 have ht:=ob he h
 obtain ⟨S,hs,hi⟩:=wc G u
 have hu:=ht.trans (hs ▸ ha S hi:(a8 G u).oddComponents.ncard≤ d)
 have hl:=pG (d:=d+1 - u.ncard) (a8 G u)
  fun c _=> Nat.sub_le_iff_le_add'.mpr (lm hd c)
 have bn:=(Nat.add_le_add_left ((Nat.mul_le_mul_right _ ht).trans hl) u.ncard).trans
  ((oa G u).le.trans hn)
 rw [← Set.ncard_eq_zero]
 generalize u.ncard=t at hu bn ⊢
 by_contra ht0
 obtain ⟨a,ha⟩:=Nat.exists_eq_add_of_le (show 1≤ t by omega)
 obtain ⟨b,hb⟩:=Nat.exists_eq_add_of_le hu
 rw [hb,ha,show 1+a+2+b+1-(1+a)=3+b by omega] at bn
 nlinarith [Nat.zero_le (a*b)]
lemma nK (he:Even (Fintype.card V)) (hn:Fintype.card V≤3*d)
  (hd:∀ x,d≤ G.degree x) (ha:∀ S:Set V,G.IsIndepSet S→ S.ncard≤ d):
  (∃M:G.Subgraph,M.IsPerfectMatching)∨
  ∃ A:Set V,Odd A.ncard∧Odd Aᶜ.ncard∧d+1≤ A.ncard∧d+1≤ Aᶜ.ncard∧
   ∀ x∈ A,∀ y∈ Aᶜ,¬ G.Adj x y:=by
 apply or_iff_not_imp_left.mpr
 rw [tutte]
 intro h
 obtain ⟨u,hu⟩:=not_forall_not.mp h
 have huu:=p9 he hn hd ha hu
 subst u
 obtain ⟨c,hc⟩:=Set.nonempty_of_ncard_ne_zero
  (show (a8 G ∅).oddComponents.ncard≠0 by have:=ob he hu; omega)
 let f:↥((⊤:G.Subgraph).deleteVerts ∅).verts→ V:=Subtype.val
 let A:=f '' c.supp
 have heq:A.ncard=c.supp.ncard:=
  Set.ncard_image_of_injective _ (show Function.Injective f from Subtype.val_injective)
 have nd:Odd A.ncard:=heq.symm ▸ (show Odd c.supp.ncard from hc)
 have mU:Odd Aᶜ.ncard:=by
  have hec:=Set.ncard_add_ncard_compl A
  rw [Nat.card_eq_fintype_card] at hec
  rw [Nat.even_iff] at he
  rw [Nat.odd_iff] at nd ⊢
  omega
 have fn:∀ x∈ A,∀ y∈ Aᶜ,¬ G.Adj x y:=by
  rintro _ ⟨x,hx,rfl⟩ y hy hxy
  exact hy ⟨⟨y,Set.mem_univ y,Set.notMem_empty y⟩,
   c.mem_supp_of_adj_mem_supp hx (kE.mpr hxy),rfl⟩
 refine ⟨A,nd,mU,?_,?_,fn⟩
 ·rw [heq]
  simpa using lm hd c
 ·obtain ⟨x,hx⟩:=Set.nonempty_of_ncard_ne_zero (show Aᶜ.ncard≠0 by
   rw [Nat.odd_iff] at mU
   omega)
  have hin:insert x (G.neighborSet x)⊆Aᶜ:=by
   rintro y (h|h)
   ·exact h.symm ▸ hx
   exact fun hy=> fn y hy x hx (Adj.symm h)
  have hl:=Set.ncard_le_ncard hin
  rw [Set.ncard_insert_of_notMem (show x∉G.neighborSet x from G.notMem_neighborSet_self),
   ← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,card_neighborSet_eq_degree] at hl
  exact (Nat.add_le_add_right (hd x) 1).trans hl
lemma tc (he:Even (Fintype.card V))
  (hd:∀ x,Fintype.card V≤2*G.degree x):
  ∃ M:G.Subgraph,M.IsPerfectMatching:=by
 obtain ⟨d,hd'⟩:=he
 have hm (x):d≤ G.degree x:=by have:=hd x; omega
 have ha (S:Set V) (hi:G.IsIndepSet S):S.ncard≤ d:=by
  rcases S.eq_empty_or_nonempty with h|⟨x,hx⟩
  ·simp [h]
  have hs:G.neighborSet x⊆Sᶜ:=fun y hy hy'=> hi hx hy' (Adj.ne hy) hy
  have hl:=Set.ncard_le_ncard hs
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,card_neighborSet_eq_degree] at hl
  have hc:=Set.ncard_add_ncard_compl S
  rw [Nat.card_eq_fintype_card] at hc
  have:=hm x
  omega
 refine (nK ⟨d,hd'⟩ (by omega) hm ha).resolve_right ?_
 rintro ⟨A,_,_,h₁,h₂,_⟩
 have hh:=Set.ncard_add_ncard_compl A
 rw [Nat.card_eq_fintype_card] at hh
 omega
end Ks.b3
namespace Ks.b3
open SimpleGraph Ks.am
variable {V:Type*} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj]
 {W A B:Finset V} {d:ℕ}
def bA (G:SimpleGraph V) (W:Finset V):=
 ∃ m:V→ V,∀ x∈ W,m x∈ W∧m (m x)=x∧x≠m x∧¬ G.Adj x (m x)
structure cV (G:SimpleGraph V) (W A B:Finset V) (d:ℕ):Prop where
 union:A∪B=W
 disjoint:Disjoint A B
 oddA:Odd A.card
 oddB:Odd B.card
 sizeA:d+1≤ A.card
 sizeB:d+1≤ B.card
 cross:∀ x∈ A,∀ y∈ B,G.Adj x y
abbrev b8 (G:SimpleGraph V) (W:Finset V):=Gᶜ.induce (W:Set V)
omit [Fintype V] [DecidableRel G.Adj] in
lemma nV {M:(b8 G W).Subgraph} (hm:M.IsPerfectMatching):
  bA G W:=by
 have h:=Subgraph.isPerfectMatching_iff.mp hm
 choose f hf using fun x=>(h x).exists
 let m:V→ V:=fun x=> if hx:x∈ W then (f ⟨x,hx⟩).val else x
 have he (x:↥W):m x.val=(f x).val:=dif_pos x.property
 refine ⟨m,fun x hx=>?_⟩
 let y:↥W:=⟨x,hx⟩
 change m y.val∈ W∧m (m y.val)=y.val∧y.val≠m y.val∧¬ G.Adj y.val (m y.val)
 rw [he,he,(h (f y)).unique (hf _) (M.symm.symm _ _ (hf y))]
 exact ⟨(f y).property,rfl,(G.compl_adj _ _).mp (induce_adj.mp (M.adj_sub (hf y)))⟩
lemma ja (G:SimpleGraph V) [DecidableRel G.Adj] (W:Finset V) (x:↥W):
  (b8 G W).degree x+(aL G x.val∩W).card=W.card:=by
 let f:↥W ↪ V:=⟨Subtype.val,Subtype.val_injective⟩
 have he:((b8 G W).neighborFinset x).map f=W \ (aL G x.val∩W):=by
  ext y
  simp only [Finset.mem_map,mem_neighborFinset,b8,induce_adj,compl_adj,
   Finset.mem_sdiff,Finset.mem_inter,bz]
  constructor
  ·rintro ⟨z,⟨hne,hna⟩,rfl⟩
   exact ⟨z.property,fun h=> h.1.elim (fun h=> hne h.symm) hna⟩
  ·rintro ⟨hy,h⟩
   exact ⟨⟨y,hy⟩,⟨fun h'=> h ⟨Or.inl h'.symm,hy⟩,fun h'=> h ⟨Or.inr h',hy⟩⟩,rfl⟩
 rw [← card_neighborFinset_eq_degree,← Finset.card_map (f:=f),he,
  Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right]
lemma wm (he:Even W.card)
  (hd:∀ x∈ W,2*(aL G x∩W).card≤ W.card):bA G W:=by
 have h:Fintype.card ↥(W:Set V)=W.card:=Fintype.card_coe W
 obtain ⟨M,hm⟩:=tc (G:=b8 G W) (h.symm ▸ he) fun x=> by
  rw [h]
  have:=hd x.val x.property
  have:=ja G W x
  omega
 exact nV hm
def fw {V:Type*} {W:Finset V} (S:Set ↥W):Finset V:=
 (Set.toFinite S).toFinset.map ⟨Subtype.val,Subtype.val_injective⟩
omit [Fintype V] in
lemma gj (S:Set ↥W):(fw S).card=S.ncard:=by
 rw [fw,Finset.card_map,Set.ncard_eq_toFinset_card]
omit [Fintype V] [DecidableRel G.Adj] in
lemma vm {S:Set ↥W} (h:(b8 G W).IsIndepSet S):
  G.IsClique ↑(fw S):=by
 intro x hx y hy hne
 obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp hx
 obtain ⟨b,hb,rfl⟩:=Finset.mem_map.mp hy
 by_contra hn
 exact h ((Set.Finite.mem_toFinset _).mp ha) ((Set.Finite.mem_toFinset _).mp hb) (fun he=> hne (he ▸ rfl))
  (induce_adj.mpr ((G.compl_adj ..).mpr ⟨hne,hn⟩))
omit [Fintype V] [DecidableRel G.Adj] in
lemma vn {S:Set ↥W} (hs:Odd S.ncard) (ht:Odd Sᶜ.ncard)
  (ha:d+1≤ S.ncard) (hb:d+1≤ Sᶜ.ncard)
  (hc:∀ x∈ S,∀ y∈ Sᶜ,¬ (b8 G W).Adj x y):
  cV G W (fw S) (fw Sᶜ) d:=by
 refine ⟨?_,?_,by rwa [gj],by rwa [gj],by rwa [gj],by rwa [gj],?_⟩
 ·ext x
  rw [Finset.mem_union]
  constructor
  ·rintro (h|h)
   all_goals
    obtain ⟨a,_,rfl⟩:=Finset.mem_map.mp h
    exact a.property
  intro hx
  by_cases h:(⟨x,hx⟩:↥W)∈ S
  ·exact Or.inl (Finset.mem_map.mpr ⟨⟨x,hx⟩,(Set.Finite.mem_toFinset _).mpr h,rfl⟩)
  exact Or.inr (Finset.mem_map.mpr ⟨⟨x,hx⟩,(Set.Finite.mem_toFinset _).mpr h,rfl⟩)
 ·refine Finset.disjoint_left.mpr fun x hx hy=>?_
  obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp hx
  obtain ⟨b,hb,he⟩:=Finset.mem_map.mp hy
  have he':b=a:=Subtype.ext he
  subst b
  exact ((Set.Finite.mem_toFinset _).mp hb) ((Set.Finite.mem_toFinset _).mp ha)
 intro x hx y hy
 obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp hx
 obtain ⟨b,hb,rfl⟩:=Finset.mem_map.mp hy
 have hn:a≠b:=fun h=>((Set.Finite.mem_toFinset _).mp hb) (h ▸ (Set.Finite.mem_toFinset _).mp ha)
 by_contra h
 exact hc a ((Set.Finite.mem_toFinset _).mp ha) b ((Set.Finite.mem_toFinset _).mp hb)
  (induce_adj.mpr ((G.compl_adj ..).mpr ⟨fun he=> hn (Subtype.ext he),h⟩))
end Ks.b3
namespace Ks.b3
open SimpleGraph Ks.am
variable {V:Type*} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj]
 {W A B:Finset V} {d:ℕ}
omit [Fintype V] [DecidableRel G.Adj] in
lemma cV.symm (h:cV G W A B d):cV G W B A d:=
 ⟨(Finset.union_comm _ _).trans h.union,h.disjoint.symm,h.oddB,h.oddA,h.sizeB,h.sizeA,
  fun _ hy _ hx=>(h.cross _ hx _ hy).symm⟩
omit [Fintype V] [DecidableRel G.Adj] in
lemma bA.join (ha:bA G A) (hb:bA G B) (hd:Disjoint A B):
  bA G (A∪B):=by
 obtain ⟨f,hf⟩:=ha
 obtain ⟨g,hg⟩:=hb
 refine ⟨fun x=> if x∈ A then f x else g x,fun x hx=>?_⟩
 rcases Finset.mem_union.mp hx with h|h
 ·obtain ⟨hm,he,hn,ha⟩:=hf x h
  simp only [if_pos h,if_pos hm]
  exact ⟨Finset.mem_union_left _ hm,he,hn,ha⟩
 obtain ⟨hm,he,hn,ha⟩:=hg x h
 simp only [if_neg (Finset.disjoint_right.mp hd h),if_neg (Finset.disjoint_right.mp hd hm)]
 exact ⟨Finset.mem_union_right _ hm,he,hn,ha⟩
omit [Fintype V] [DecidableRel G.Adj] in
lemma cV.cR (h:cV G W A B d) {x:V}:x∈ W↔x∈ A∨x∈ B:=by
 rw [← h.union,Finset.mem_union]
end Ks.b3
namespace Kb
open Ks.b3
variable {W I:Type} [Fintype W] [Fintype I] {G:SimpleGraph W}
 [DecidableRel G.Adj] {x y:W} {U A B S T:Finset W} {c:W→ Option I}
 {d n r m p t a h z N k:ℕ}
variable {X Y:Finset W}
lemma lh (G:SimpleGraph W) [DecidableRel G.Adj] (x:W) (S:Finset W):
  (am.aL Gᶜ x∩S).card=ae G x S:=by
 unfold ae
 congr 1
 ext y
 rw [Finset.mem_inter,am.bz,Finset.mem_filter,SimpleGraph.compl_adj]
 by_cases h:y=x
 ·simp [h]
 simp [h,Ne.symm h,and_comm]
lemma wk (he:Even U.card) (hm:∀ x∈ U,2*ae G x U≤ U.card):
  bA Gᶜ U:=by
 apply wm he
 intro x hx
 rw [lh]
 exact hm x hx
lemma wi (he:Even U.card) (hn:U.card≤3*k)
  (hm:∀ x∈ U,k+ae G x U≤ U.card)
  (ha:∀ S⊆U,k< S.card→∃ x∈ S,∃ y∈ S,G.Adj x y):
  bA Gᶜ U∨∃ X Y,cV Gᶜ U X Y k:=by
 have h:Fintype.card ↥(U:Set W)=U.card:=Fintype.card_coe U
 have hh (x:↥U):k≤(b8 Gᶜ U).degree x:=by
  have:=hm _ x.property
  have hk:=ja Gᶜ U x
  rw [lh] at hk
  omega
 have hcl (S:Set ↥U) (hi:(b8 Gᶜ U).IsIndepSet S):S.ncard≤ k:=by
  rw [← gj]
  by_contra! ht
  obtain ⟨x,hx,y,hy,hxy⟩:=ha (fw S)
   (by intro v hv; obtain ⟨u,_,rfl⟩:=Finset.mem_map.mp hv; exact u.property) ht
  exact ((G.compl_adj _ _).mp (vm hi hx hy hxy.ne)).2 hxy
 rcases nK (h.symm ▸ he) (h.trans_le hn) hh hcl with ⟨M,hm⟩|⟨S,h₁,h₂,ha,hb,hc⟩
 ·exact Or.inl (nV hm)
 exact Or.inr ⟨_,_,vn h₁ h₂ ha hb hc⟩
omit [DecidableRel G.Adj] [Fintype W] in
lemma wj (hxy:G.Adj x y):bA Gᶜ {x,y}:=by
 refine ⟨Equiv.swap x y,?_⟩
 intro z hz
 simp only [Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz with rfl|rfl<;> simp [SimpleGraph.compl_adj,hxy,hxy.ne,hxy.symm,hxy.ne.symm]
omit [DecidableRel G.Adj] [Fintype W] in
lemma wl (hp:bA Gᶜ U) (hn:U.card=2*N):bF G U 2 N:=by
 induction N generalizing U with
 | zero=> exact ⟨∅,rfl,by simp,by simp⟩
 | succ N ih=>
  obtain ⟨x,hx⟩:=Finset.card_pos.mp (show 0< U.card by omega)
  obtain ⟨f,hf⟩:=hp
  obtain ⟨hy,he,hne,hna⟩:=hf x hx
  have he':G.Adj x (f x):=Classical.byContradiction fun h=>
   hna ((G.compl_adj _ _).mpr ⟨hne,h⟩)
  let T:Finset W:={x,f x}
  have hs:T⊆U:=by
   intro z hz
   rcases Finset.mem_insert.mp hz with rfl|h
   ·exact hx
   ·rwa [Finset.mem_singleton.mp h]
  have ht:T.card=2:=Finset.card_pair hne
  have hh:bA Gᶜ (U \ T):=by
   refine ⟨f,fun y h=>?_⟩
   obtain ⟨hy,hny⟩:=Finset.mem_sdiff.mp h
   obtain ⟨ha,hb,hc,hd⟩:=hf y hy
   refine ⟨Finset.mem_sdiff.mpr ⟨ha,?_⟩,hb,hc,hd⟩
   intro h
   apply hny
   rw [← hb]
   rcases Finset.mem_insert.mp h with h|h
   ·simp [T,h]
   ·rw [Finset.mem_singleton.mp h,he]
    simp [T]
  obtain ⟨Q,hq,hsq,a6⟩:=ih hh (by have:=Finset.card_sdiff_add_card_eq_card hs; omega)
  have hd (D) (hD:D∈ Q):Disjoint T D:=
   Finset.disjoint_left.mpr fun _ ht' hv=>(Finset.mem_sdiff.mp ((hsq D hD).1 hv)).2 ht'
  have hn':T∉Q:=fun h=> Finset.disjoint_left.mp (hd _ h)
   (show x∈ T by simp [T]) (by simp [T])
  refine ⟨insert T Q,by rw [Finset.card_insert_of_notMem hn',hq],?_,?_⟩
  ·intro D hD
   rcases Finset.mem_insert.mp hD with rfl | hD
   ·refine ⟨hs,G.isNClique_iff.mpr ⟨?_,ht⟩⟩
    simp only [T,Finset.coe_insert,Finset.coe_singleton]
    exact SimpleGraph.isClique_pair.mpr fun _=> he'
   exact ⟨(hsq D hD).1.trans Finset.sdiff_subset,(hsq D hD).2⟩
  ·rw [Finset.coe_insert]
   exact a6.insert (fun _ hD _=> hd _ hD)
end Kb
namespace Kb
open Ks.b3
variable {W I:Type} [Fintype W] [Fintype I] {G:SimpleGraph W}
 [DecidableRel G.Adj] {x y:W} {U A B S T:Finset W} {c:W→ Option I}
 {d n r m p t a h z N k:ℕ}
variable {X Y:Finset W}
variable (P:ah G c d t m p a h z)
include P
lemma ah.nG (ht:t=2) (hs:U⊆ab c none)
  (hb:2*m≤ U.card+4*h) (he:Even U.card) (hn:¬ bA Gᶜ U):
  ∃ X Y,cV Gᶜ U X Y (m-4*h):=by
 obtain ⟨_,_,_,_,_,_,hm,hz⟩:=P.ck
 have hu:=(Finset.card_le_card hs).trans P.vf
 rw [ht] at hu
 refine (wi he (by omega) (fun x _=>?_) (fun S hS hK=>?_)).resolve_left hn
 ·have:=P.b1 x U
  omega
 exact (P.strong ht.ge).ce (hS.trans hs) (by omega)
omit [Fintype W] [Fintype I] P in
lemma vK (hn:∀ y∈ Y,¬ G.Adj x y):ae G x Y=Y.card:=by
 rw [ae,Finset.filter_true_of_mem hn]
lemma ah.kt (hd:Disjoint X Y) (hl:m-4*h+1≤ Y.card)
  (hn:∀ y∈ Y,¬ G.Adj x y):ae G x X≤4*h:=by
 have hh:=(eU G x hd).le.trans (P.b1 _ _)
 rw [vK hn] at hh
 omega
lemma ah.n0 (s:cV Gᶜ U X Y (m-4*h)) (hx:x∈ X):
  bA Gᶜ (X.erase x):=by
 have he:=Finset.card_erase_add_one hx
 obtain ⟨l,hl⟩:=s.oddA
 refine wk ⟨l,by omega⟩ (fun y hy=>?_)
 have hle:=(cL G y (Finset.erase_subset x X)).trans
  (P.kt s.disjoint s.sizeB fun w hw=>
   ((G.compl_adj _ _).mp (s.cross _ (Finset.mem_of_mem_erase hy) _ hw)).2)
 have:=s.sizeA
 have:=P.ck.2.2.2.2.2.2.1
 omega
lemma ah.ku {v:W} (hv:v∈ U)
  (s:cV Gᶜ (U.erase v) X Y (m-4*h))
  (hx:x∈ X) (hvx:G.Adj v x) (hy:y∈ Y):
  bA Gᶜ (U.erase y):=by
 have hv' (u:W) (hu:u∈ X∨u∈ Y):=Finset.mem_erase.mp (s.cR.mpr hu)
 have hxy:=Finset.disjoint_left.mp s.disjoint hx
 have hx':=(hv' x (Or.inl hx)).2
 have hd:Disjoint (X.erase x) (Y.erase y):=
  s.disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
 have hs:Disjoint ({v,x}:Finset W) (X.erase x∪Y.erase y):=by
  refine Finset.disjoint_right.mpr ?_
  intro u hu hh
  simp only [Finset.mem_insert,Finset.mem_singleton] at hh
  rcases Finset.mem_union.mp hu with hu | hu
  ·exact hh.elim (hv' u (Or.inl (Finset.mem_of_mem_erase hu))).1 (Finset.mem_erase.mp hu).1
  ·exact hh.elim (hv' u (Or.inr (Finset.mem_of_mem_erase hu))).1 fun h=>
    hxy (h ▸ Finset.mem_of_mem_erase hu)
 have he:({v,x}:Finset W)∪(X.erase x∪Y.erase y)=U.erase y:=by
  ext u
  by_cases e:u=v
  ·subst u
   simp [hv,(hv' y (Or.inr hy)).1.symm]
  by_cases f:u=x
  ·subst u
   have:x≠y:=by rintro rfl; contradiction
   simp [hx',this]
  by_cases g:u=y
  ·subst u
   simp [e,f,Finset.disjoint_right.mp s.disjoint hy]
  have iff':=s.cR (x:=u)
  simp only [Finset.mem_erase,ne_eq,e,not_false_eq_true,true_and] at iff'
  simp [e,f,g,iff']
 rw [← he]
 exact (wj hvx).join ((P.n0 s hx).join (P.n0 s.symm hy) hd) hs
end Kb
namespace Kb
open Ks.b3
variable {W I:Type} [Fintype W] [Fintype I] {G:SimpleGraph W}
 [DecidableRel G.Adj] {x y:W} {U A B S T:Finset W} {c:W→ Option I}
 {d n r m p t a h z N k:ℕ}
variable {X Y:Finset W}
def c7 {W:Type} (G:SimpleGraph W) (U:Finset W):=
 U.filter fun x=> bA Gᶜ (U.erase x)
omit [DecidableRel G.Adj] [Fintype W] in
lemma d3:x∈ c7 G U↔x∈ U∧bA Gᶜ (U.erase x):=Finset.mem_filter
variable (P:ah G c d t m p a h z)
include P
lemma ah.nU (ht:t=2) (hs:U⊆ab c none)
  (hb:2*m+1≤ U.card+4*h) (he:Odd U.card)
  (hx:x∈ U) (hn:x∉c7 G U):
  ∃ X Y,cV Gᶜ (U.erase x) X Y (m-4*h)∧Y⊆c7 G U:=by
 have her:=Finset.card_erase_add_one hx
 obtain ⟨l,hl⟩:=he
 obtain ⟨X,Y,s⟩:=P.nG ht ((Finset.erase_subset x U).trans hs) (by omega)
  ⟨l,by omega⟩ (fun hp=> hn (d3.mpr ⟨hx,hp⟩))
 have bD:0< aq G x (U.erase x):=by
  have:=P.ck.2.2.2.2.2.2.1
  have:=P.ck.1
  have:=P.b1 x (U.erase x)
  have:=bj G x (U.erase x)
  omega
 obtain ⟨y,hy⟩:=Finset.card_pos.mp bD
 obtain ⟨hy,ha⟩:=Finset.mem_filter.mp hy
 rcases s.cR.mp hy with hy|hy
 ·exact ⟨X,Y,s,fun _ hw=> d3.mpr
   ⟨Finset.mem_of_mem_erase (s.cR.mpr (Or.inr hw)),P.ku hx s hy ha hw⟩⟩
 exact ⟨Y,X,s.symm,fun _ hw=> d3.mpr
  ⟨Finset.mem_of_mem_erase (s.cR.mpr (Or.inl hw)),P.ku hx s.symm hy ha hw⟩⟩
lemma ah.vz (ht:t=2) (hs:U⊆ab c none)
  (hb:2*m+1≤ U.card+4*h) (he:Odd U.card):
  m - 4*h+1≤(c7 G U).card:=by
 by_cases ai:U⊆c7 G U
 ·have:=P.ck.2.2.2.2.2.2.1
  exact le_trans (by omega) (Finset.card_le_card ai)
 obtain ⟨x,hx,hn⟩:=Finset.not_subset.mp ai
 obtain ⟨_,_,s,h⟩:=P.nU ht hs hb he hx hn
 exact s.sizeB.trans (Finset.card_le_card h)
lemma ah.v9 (ht:t=2) (hs:U⊆ab c none)
  (hb:2*m+1≤ U.card+4*h) (he:Odd U.card)
  (hx:x∈ U) (hy:y∈ U) (hne:x≠y)
  (hc:(aM G {x,y} (ab c none)).card≤ h):
  x∈ c7 G U∨y∈ c7 G U:=by
 by_contra! hn
 obtain ⟨X,Y,s,ai⟩:=P.nU ht hs hb he hx hn.1
 have hY:=(s.cR.mp (Finset.mem_erase.mpr ⟨hne.symm,hy⟩)).resolve_right
  (fun h=> hn.2 (ai h))
 have h₁:=P.kt s.disjoint s.sizeB (x:=x) fun w hw h=>
  hn.2 (d3.mpr ⟨hy,P.ku hx s.symm hw h hY⟩)
 have h₂:=P.kt s.disjoint s.sizeB (x:=y) fun w hw=>
  ((G.compl_adj _ _).mp (s.cross y hY w hw)).2
 have h₃:=cz G (U:={x,y}) (S:=X) (m:=4*h)
  (by simp [h₁,h₂])
 rw [Finset.card_pair hne] at h₃
 have h₄:X⊆ab c none:=
  fun _ hu=> hs (Finset.mem_of_mem_erase (s.cR.mpr (Or.inl hu)))
 have hh:(aM G {x,y} X).card≤ h:=
  le_trans (Finset.card_le_card fun _ hu=>
   aT.mpr ⟨h₄ (aT.mp hu).1,(aT.mp hu).2⟩) hc
 have:=s.sizeA
 have:=P.ck.2.2.2.2.2.2.1
 omega
lemma ah.wF (ht:t=2) (hs:U⊆ab c none)
  (hb:2*m+1≤ U.card+4*h) (he:Odd U.card)
  (hp:∀ x∈ S,c x≠none) (hc:S.card=2):
  ∃ v∈ c7 G U,∀ x∈ S,G.Adj v x:=by
 have h₁:c7 G U⊆ab c none:=fun _ hv=> hs (d3.mp hv).1
 have h₂:=cz G (U:=S) (S:=c7 G U) (m:=5*h)
  fun x hx=>(cL G x h₁).trans (P.n4 (hp x hx))
 rw [hc] at h₂
 have:=P.vz ht hs hb he
 have:=P.ck.2.2.2.2.2.2.1
 obtain ⟨v,hv⟩:=Finset.card_pos.mp (show 0<(aM G S (c7 G U)).card by omega)
 exact ⟨v,aT.mp hv⟩
end Kb
namespace Kb
open Ks.b3
variable {W I:Type} [Fintype W] [Fintype I] {G:SimpleGraph W}
 [DecidableRel G.Adj] {x y:W} {U A B S T:Finset W} {c:W→ Option I}
 {d n r m p t a h z N k:ℕ}
variable {X Y:Finset W}
structure dL {W I:Type} [Fintype W] (G:SimpleGraph W) [DecidableRel G.Adj]
  (c:W→ Option I) (a h:ℕ) (u v w:W):Prop where
 aV:c u=none
 left:c v=none
 right:c w=none
 good_left:v∉aJ G c a
 good_right:w∉aJ G c a
 diff:v≠w
 edge_left:G.Adj u v
 edge_right:G.Adj u w
 few:(aM G {v,w} (ab c none)).card≤ h
omit [Fintype W] [Fintype I] in
lemma oF (hm:2*m≤ B.card+1) (hd:∀ u,ae G u B≤ m)
  (hx:x∈ B) (hy:y∈ B) (hn:x≠y) (he:¬ G.Adj x y):
  ∃ u∈ B,G.Adj u x∧G.Adj u y:=by
 let F (x:W):=insert x (B.filter (G.Adj x))
 have hs (x:W) (h:x∈ B):F x⊆B:=
  Finset.insert_subset h (Finset.filter_subset _ _)
 have hb (x:W):B.card+1≤(F x).card+m:=by
  unfold F
  rw [Finset.card_insert_of_notMem (by simp)]
  have hh:=bj G x B
  unfold aq at hh
  have:=hd x
  omega
 have hi:0<(F x∩F y).card:=by
  have:=Finset.card_le_card (Finset.union_subset (hs x hx) (hs y hy))
  have:=Finset.card_union_add_card_inter (F x) (F y)
  have:=hb x
  have:=hb y
  omega
 obtain ⟨u,hu⟩:=Finset.card_pos.mp hi
 obtain ⟨h₁,h₂⟩:=Finset.mem_inter.mp hu
 refine ⟨u,hs x hx h₁,?_⟩
 rcases Finset.mem_insert.mp h₁ with rfl | h₁
 ·exact ((Finset.mem_insert.mp h₂).elim hn fun h=> he (Finset.mem_filter.mp h).2.symm).elim
 have hau:=(Finset.mem_filter.mp h₁).2
 rcases Finset.mem_insert.mp h₂ with rfl | h₂
 ·exact (he hau).elim
 exact ⟨hau.symm,(Finset.mem_filter.mp h₂).2.symm⟩
variable (P:ah G c d t m p a h z)
include P
lemma ah.o6 (ht:t=2) (ha:∀ i,(ab c (some i)).card≤ m):
  2*m≤(ab c none).card+1:=by
 have hh:=Finset.sum_le_sum (s:=Finset.univ) fun i _=> ha i
 rw [Finset.sum_const,smul_eq_mul,Finset.card_univ] at hh
 have bY:=cn c
 rw [Fintype.sum_option] at bY
 have hh':=P.aO.order.1
 rw [← P.total,ht,add_mul] at hh'
 omega
lemma ah.vY (ht:t=2) (ha:∀ i,(ab c (some i)).card≤ m)
  (hn:¬∃u v w,dL G c a h u v w) (hs:U⊆ab c none)
  (hl:(ab c none \ U).card≤ h)
  (hg:∀ x∈ U,x∉aJ G c a) (he:Even U.card):bA Gᶜ U:=by
 have hm:=P.o6 ht ha
 have hu:=Finset.card_sdiff_add_card_eq_card hs
 have:=P.ck.1
 by_contra hp
 obtain ⟨X,Y,s⟩:=P.nG ht hs (by omega) he hp
 obtain ⟨v,hv⟩:=Finset.card_pos.mp ((Nat.succ_pos _).trans_le s.sizeA)
 obtain ⟨w,hw⟩:=Finset.card_pos.mp ((Nat.succ_pos _).trans_le s.sizeB)
 have hvu:=s.cR.mpr (Or.inl hv)
 have hwu:=s.cR.mpr (Or.inr hw)
 obtain ⟨hne,hna⟩:=(G.compl_adj _ _).mp (s.cross _ hv _ hw)
 obtain ⟨u,hu,hv',hw'⟩:=oF hm (fun x=> P.b1 x _) (hs hvu) (hs hwu) hne hna
 refine hn ⟨u,v,w,ar.mp hu,ar.mp (hs hvu),ar.mp (hs hwu),
  hg v hvu,hg w hwu,hne,hv',hw',le_trans (Finset.card_le_card ?_) hl⟩
 intro y hy
 obtain ⟨h₁,h₂⟩:=aT.mp hy
 refine Finset.mem_sdiff.mpr ⟨h₁,fun h=>?_⟩
 rcases s.cR.mp h with h|h
 ·exact ((G.compl_adj _ _).mp (s.cross _ h _ hw)).2 (h₂ w (by simp))
 exact ((G.compl_adj _ _).mp (s.cross _ hv _ h)).2 (h₂ v (by simp)).symm
end Kb
namespace Ks.e2
open Ks.aF
variable {V:Type*} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj]
 {U W S T:Finset V} {x y:V} {B:ℝ}
def u6 (G:SimpleGraph V) [DecidableRel G.Adj] (x:V) (S:Finset V):ℝ:=
 ((G.neighborFinset x∩S).card:ℝ)
def oQ (G:SimpleGraph V) [DecidableRel G.Adj] (U W:Finset V):=
 ∑ x∈ U,u6 G x W
def k7 (G:SimpleGraph V) [DecidableRel G.Adj] (U:Finset V):=oQ G U Uᶜ
end Ks.e2
namespace Ks.e2
variable {V:Type*} {G:SimpleGraph V} {U:Finset V} {M N:Finset (V×V)}
 {x y:V} {i:V×V}
def bi (i:V×V):Finset V:={i.1,i.2}
def a1 (M:Finset (V×V)):Finset V:=M.biUnion bi
structure bc (G:SimpleGraph V) (U:Finset V) (M:Finset (V×V)):Prop where
 inside:∀ i∈ M,i.1∈ U∧i.2∈ U
 ce:∀ i∈ M,G.Adj i.1 i.2
 da:(M:Set (V×V)).PairwiseDisjoint bi
def kU (G:SimpleGraph V) (U:Finset V) (M:Finset (V×V)):Prop:=
 ∀ x∈ U,∀ y∈ U,G.Adj x y→ x∈ a1 M∨y∈ a1 M
lemma fB:x∈ a1 M↔∃ i∈ M,x=i.1∨x=i.2:=by
 simp [a1,bi]
lemma bc.subset (h:bc G U M) (hs:N⊆M):bc G U N:=
 ⟨fun i hi=> h.inside i (hs hi),fun i hi=> h.ce i (hs hi),
  fun _ hi _ hj he=> h.da (hs hi) (hs hj) he⟩
lemma bc.ot (h:bc G U M):a1 M⊆U:=by
 intro x hx
 obtain ⟨i,hi,rfl|rfl⟩:=fB.mp hx
 ·exact (h.inside i hi).1
 exact (h.inside i hi).2
lemma bc.x3 (h:bc G U M):(a1 M).card=2*M.card:=by
 rw [a1,Finset.card_biUnion h.da]
 calc
  _=∑ _∈ M,2:=Finset.sum_congr rfl fun i hi=> Finset.card_pair (h.ce i hi).ne
  _=_:=by simp [Nat.mul_comm]
lemma bc.insert (h:bc G U M) (hx:x∈ U) (hy:y∈ U)
  (he:G.Adj x y) (ht:x∉a1 M) (hu:y∉a1 M):
  bc G U (insert (x,y) M):=by
 have hd (i) (hi:i∈ M):Disjoint (bi (x,y)) (bi i):=by
  apply Finset.disjoint_left.mpr
  intro v hv hm
  have hn:v∈ a1 M:=Finset.mem_biUnion.mpr ⟨i,hi,hm⟩
  rcases (show v=x∨v=y by simpa [bi] using hv) with rfl|rfl
  ·exact ht hn
  exact hu hn
 constructor
 ·intro i hi
  rcases Finset.mem_insert.mp hi with rfl|hi'
  ·exact ⟨hx,hy⟩
  exact h.inside i hi'
 ·intro i hi
  rcases Finset.mem_insert.mp hi with rfl|hi'
  ·exact he
  exact h.ce i hi'
 intro i hi j hj hn
 rcases Finset.mem_insert.mp hi with he|hi'
 ·subst i
  exact hd j ((Finset.mem_insert.mp hj).resolve_left hn.symm)
 rcases Finset.mem_insert.mp hj with he|hj'
 ·subst j; exact (hd i hi').symm
 exact h.da hi' hj' hn
end Ks.e2
namespace Ks.e2
variable {W:Type*} {G:SimpleGraph W} {A:Finset W} {M:Finset (W×W)}
 {x y u v:W} {k:ℕ}
lemma bc.lv (h:bc G A M) {i:W×W} (hi:i∈ M):
  Disjoint (bi i) (a1 (M.erase i)):=by
 apply Finset.disjoint_left.mpr
 intro x hx hx'
 obtain ⟨j,hj,he⟩:=Finset.mem_biUnion.mp hx'
 obtain ⟨hne,hj⟩:=Finset.mem_erase.mp hj
 exact Finset.disjoint_left.mp (h.da hi hj hne.symm) hx he
lemma bc.k5 (h:bc G A M) (hx:x∈ A) (hy:y∈ A) (hne:x≠y)
  (h₁:x∉a1 M) (h₂:y∉a1 M) (hi:(u,v)∈ M) (e₁:G.Adj x u)
  (e₂:G.Adj y v):∃ L,bc G A L∧L.card=M.card+1:=by
 let R:=M.erase (u,v)
 have hs:R⊆M:=Finset.erase_subset _ _
 have hu:u∉a1 R:=Finset.disjoint_left.mp (h.lv hi) (by simp [bi])
 have hv:v∉a1 R:=Finset.disjoint_left.mp (h.lv hi) (by simp [bi])
 have ai:a1 R⊆a1 M:=Finset.biUnion_subset_biUnion_of_subset_left _ hs
 have hi':=h.inside _ hi
 have hh:=(h.subset hs).insert hx hi'.1 e₁ (fun he=> h₁ (ai he)) hu
 have hyn:y≠u:=fun he=> h₂ (fB.mpr ⟨_,hi,Or.inl he⟩)
 have hvn:v≠x:=fun he=> h₁ (fB.mpr ⟨_,hi,Or.inr he.symm⟩)
 have hvu:v≠u:=(h.ce _ hi).ne.symm
 have hj:y∉a1 (Insert.insert (x,u) R):=by
  rw [a1,Finset.biUnion_insert]
  exact fun he=>(Finset.mem_union.mp he).elim
   (by simp [bi,hne.symm,hyn]) (fun he=> h₂ (ai he))
 have hk:v∉a1 (Insert.insert (x,u) R):=by
  rw [a1,Finset.biUnion_insert]
  exact fun he=>(Finset.mem_union.mp he).elim (by simp [bi,hvn,hvu]) hv
 refine ⟨_,hh.insert hy hi'.2 e₂ hj hk,?_⟩
 rw [Finset.card_insert_of_notMem (fun he=> hj (fB.mpr ⟨_,he,Or.inl rfl⟩)),
  Finset.card_insert_of_notMem (fun he=> hu (fB.mpr ⟨_,he,Or.inr rfl⟩)),
  Finset.card_erase_of_mem hi]
 have:=Finset.card_pos.mpr ⟨_,hi⟩
 omega
variable [DecidableRel G.Adj]
lemma bc.lo (h:bc G A M) (hc:kU G A M)
  (hx:x∈ A) (h₁:x∉a1 M):
  aq G x A=∑ i∈ M,aq G x (bi i):=by
 have he:A.filter (G.Adj x)=(a1 M).filter (G.Adj x):=by
  ext y
  simp only [Finset.mem_filter]
  exact ⟨fun a=>⟨(hc x hx y a.1 a.2).resolve_left h₁,a.2⟩,fun a=>⟨h.ot a.1,a.2⟩⟩
 unfold aq
 rw [he]
 simp only [Finset.card_filter]
 exact Finset.sum_biUnion h.da
lemma bc.xx (h:bc G A M)
  (bk:∀ L,bc G A L→ L.card≤ M.card)
  (hs:2*k≤ A.card) (hd:∀ x∈ A,k≤ aq G x A):k≤ M.card:=by
 by_contra! hlt
 have hc:kU G A M:=by
  intro x hx y hy he
  by_contra! hno
  have hh:=bk _ (h.insert hx hy he hno.1 hno.2)
  rw [Finset.card_insert_of_notMem (fun hh=> hno.1 (fB.mpr ⟨_,hh,Or.inl rfl⟩))] at hh
  omega
 have na:1<(A \ a1 M).card:=by
  have:=Finset.card_sdiff_add_card_eq_card h.ot
  rw [h.x3] at this
  omega
 obtain ⟨x,hx,y,hy,hne⟩:=Finset.one_lt_card.mp na
 obtain ⟨hx,h₁⟩:=Finset.mem_sdiff.mp hx
 obtain ⟨hy,h₂⟩:=Finset.mem_sdiff.mp hy
 have tt (i:W×W) (hi:i∈ M):
   aq G x (bi i)+aq G y (bi i)≤2:=by
  obtain ⟨u,v⟩:=i
  have h₃ (a:G.Adj x u) (b:G.Adj y v):False:=by
   obtain ⟨L,hL,he⟩:=h.k5 hx hy hne h₁ h₂ hi a b
   have:=bk _ hL
   omega
  have h₄ (a:G.Adj y u) (b:G.Adj x v):False:=by
   obtain ⟨L,hL,he⟩:=h.k5 hy hx hne.symm h₂ h₁ hi a b
   have:=bk _ hL
   omega
  have hu:u≠v:=(h.ce _ hi).ne
  simp only [aq,bi,Finset.card_filter,Finset.sum_pair hu]
  split_ifs<;> first | omega | exact (h₃ (by assumption) (by assumption)).elim |
   exact (h₄ (by assumption) (by assumption)).elim
 have he:=Finset.sum_le_sum tt
 rw [Finset.sum_add_distrib,← h.lo hc hx h₁,← h.lo hc hy h₂,
  Finset.sum_const,smul_eq_mul] at he
 have:=hd x hx
 have:=hd y hy
 omega
lemma xw [Fintype W] (hs:2*k≤ A.card) (hd:∀ x∈ A,k≤ aq G x A):
  ∃ M,bc G A M∧M.card=k:=by
 obtain ⟨M,hM⟩:∃ M,bc G A M:=⟨∅,by constructor<;> simp⟩
 obtain ⟨L,hL,bk⟩:=Finset.exists_max_image
  (Finset.univ.filter (bc G A)) Finset.card
  ⟨M,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hM⟩⟩
 have h:=(Finset.mem_filter.mp hL).2
 obtain ⟨S,hs',he⟩:=Finset.exists_subset_card_eq (h.xx
  (fun T ht=> bk _ (Finset.mem_filter.mpr ⟨Finset.mem_univ T,ht⟩)) hs hd)
 exact ⟨_,h.subset hs',he⟩
end Ks.e2
namespace Kb
open Ks.e2
def kH {W I:Type} [Fintype W] (G:SimpleGraph W) [DecidableRel G.Adj]
  (c:W→ Option I) (a:ℕ):SimpleGraph W where
 Adj x y:=G.Adj x y∧dx G c a {x,y}
 symm:=by
  constructor
  intro x y h
  exact ⟨h.1.symm,by rw [Finset.pair_comm]; exact h.2⟩
 loopless:=⟨fun x h=> h.1.ne rfl⟩
structure b4 {W I:Type} [Fintype W] (G:SimpleGraph W) [DecidableRel G.Adj]
  (c:W→ Option I) (a:ℕ) (i:Option I) (k:ℕ) (U:Finset W):Prop where
 sub:U⊆ab c i
 size:U.card=k
 clique:G.IsClique U
 safe:dx G c a U
open Ks.b3
variable {W I:Type} [Fintype W] [Fintype I] {G:SimpleGraph W}
 [DecidableRel G.Adj] {x y:W} {U A B S T:Finset W} {c:W→ Option I}
 {d n r m p t a h z N k:ℕ}
variable {X Y:Finset W}
variable {i:Option I}
omit [Fintype I] in
lemma b4.cH (s:b4 G c a i k U) (j:Option I):
  aj c U j=if i=j then k else 0:=by
 by_cases h:i=j
 ·rw [if_pos h,← h,Kb.cH,Finset.inter_eq_left.mpr s.sub,s.size]
 rw [if_neg h,aj,Finset.filter_false_of_mem
  (fun x hx he=> h ((ar.mp (s.sub hx)).symm.trans he)),Finset.card_empty]
omit [Fintype I] in
lemma kI (hx:x∈ ab c i) (hy:y∈ ab c i)
  (he:G.Adj x y) (hs:c x≠none∨x∉aJ G c a∨y∉aJ G c a):
  (kH G c a).Adj x y:=by
 refine ⟨he,fun v hv h hv' w hw hw'=>?_⟩
 have hh:=(ar.mp hx).trans (ar.mp hy).symm
 simp only [Finset.mem_insert,Finset.mem_singleton] at hv hw
 rcases hv with rfl|rfl<;> rcases hw with rfl|rfl<;> first | rfl | grind
variable (P:ah G c d t m p a h z)
include P
lemma ah.xs (i:Option I) (x:W) (hx:x∈ ab c i):
  ∃ T:Finset W,T⊆ab c i∧(ab c i).card≤ T.card+m∧
   ∀ y∈ T,(kH G c a).Adj x y:=by
 let A:=ab c i
 have he:=bj G x A
 by_cases e:c x≠none∨x∉aJ G c a
 ·have:=P.b1 x A
  refine ⟨A.filter (G.Adj x),Finset.filter_subset _ _,?_,fun y hy=>?_⟩
  ·change A.card≤ aq G x A+m
   omega
  obtain ⟨hy,ha⟩:=Finset.mem_filter.mp hy
  exact kI hx hy ha (e.imp_right Or.inl)
 push Not at e
 have ei:=(ar.mp hx).symm.trans e.1
 have h':ae G x A+a≤ m:=by
  dsimp [A]
  rw [ei]
  exact P.qe e.2
 let T:=A.filter (G.Adj x)
 refine ⟨T \ aJ G c a,Finset.sdiff_subset.trans (Finset.filter_subset _ _),?_,
  fun y hy=>?_⟩
 ·have hh:=Finset.le_card_sdiff (aJ G c a) T
  have:=P.rare
  change T.card+_=A.card at he
  change A.card≤_+m
  omega
 obtain ⟨hy,hb⟩:=Finset.mem_sdiff.mp hy
 obtain ⟨hy,ha⟩:=Finset.mem_filter.mp hy
 exact kI hx hy ha (Or.inr (Or.inr hb))
lemma ah.eX (hs:2*k≤(ab c i).card)
  (hm:0< k→ m+k≤(ab c i).card):
  ∃ E:Fin k→ Finset W,(∀j,b4 G c a i 2 (E j))∧
   (Set.univ:Set (Fin k)).PairwiseDisjoint E:=by
 have hd (x:W) (hx:x∈ ab c i):k≤ aq (kH G c a) x (ab c i):=by
  by_cases h:0< k
  ·obtain ⟨T,ht,hc,ha⟩:=P.xs i x hx
   have:=hm h
   exact le_trans (show k≤ T.card by omega)
    (Finset.card_le_card fun y hy=> Finset.mem_filter.mpr ⟨ht hy,ha y hy⟩)
  omega
 obtain ⟨M,hM,hk⟩:=xw hs hd
 let e:=(Fintype.equivFinOfCardEq (show Fintype.card ↥M=k from
  (Fintype.card_coe M).trans hk)).symm
 refine ⟨fun j=> bi (e j).val,fun j=>?_,fun j _ l _ hn=>?_⟩
 ·obtain ⟨h₁,h₂⟩:=hM.inside _ (e j).property
  obtain ⟨ha,hb⟩:=hM.ce _ (e j).property
  refine ⟨?_,Finset.card_pair ha.ne,?_,hb⟩
  ·exact Finset.insert_subset h₁ (Finset.singleton_subset_iff.mpr h₂)
  simp only [bi,Finset.coe_insert,Finset.coe_singleton]
  exact SimpleGraph.isClique_pair.mpr fun _=> ha
 exact hM.da (e j).property (e l).property fun he=> hn (e.injective (Subtype.ext he))
end Kb
namespace Kb
structure dg {W I J:Type} [Fintype W] [Fintype J] (c:W→ Option I)
  (d t m a N:ℕ) (f:Option I→ℕ) (src dst:J→ Option I):Prop where
 distinct:∀ j,src j≠dst j
 gN:∀ i:I,(ab c (some i)).card+(ab dst (some i)).card=
  N+f (some i)+(ab src (some i)).card
 eX:∀ i,ak t i=1→0<(ab src i).card→
  m+(ab src i).card≤(ab c i).card
 length:Fintype.card J≤8*((d+1)*a)
 parity:t=2→∀ i,m<(ab c (some i)).card→∃ j,src j=some i∧dst j=none
def bS (t m v u:ℕ):=if t=2∧m< v then max 1 (v-u) else v-u
def dD (t m v u:ℕ):=u+bS t m v u - v
lemma ly (t m v u:ℕ):v+dD t m v u=u+bS t m v u:=by
 unfold dD bS
 split<;> omega
lemma lz {v u m t:ℕ} (hd:min m v≤ u) (hp:0< bS t m v u):
  m+bS t m v u≤ v:=by
 unfold bS at*
 split_ifs at*<;> omega
variable {W I:Type} [Fintype W] [Fintype I] {G:SimpleGraph W}
 [DecidableRel G.Adj] {x y:W} {U A B S T:Finset W} {c:W→ Option I}
 {d n r m p t a h z N k:ℕ}
 {j i:Option I} {f:Option I→ℕ} {J:Type} [Fintype J]
variable (P:ah G c d t m p a h z) (F:cl c d t m p N f)
include P F
lemma ah.lA:N≤ m∧m≤ N+a+1:=by
 have he:=F.order
 have hb:=F.small.trans P.aO.step
 have ho:=P.aO.order
 have hp:=Nat.le_mul_of_pos_left (a+1) (Nat.succ_pos d)
 constructor
 ·exact Nat.le_of_lt_succ ((Nat.mul_lt_mul_left (Nat.succ_pos d)).mp
   (show (d+1)*N<(d+1)*(m+1) by omega))
 apply Nat.le_of_mul_le_mul_left _ (show 0< d+1 by omega)
 rw [add_assoc,mul_add]
 change a+1≤(d+1)*(a+1) at hp
 omega
lemma ah.qD (i:I):
  bS t m (ab c (some i)).card (N+f (some i))+
  dD t m (ab c (some i)).card (N+f (some i))≤8*a:=by
 have hf:=(Finset.single_le_sum (f:=f) (fun _ _=> Nat.zero_le _) (Finset.mem_univ (some i))).trans
  (F.small.trans P.aO.step)
 have:=P.upper i
 have:=P.lower i
 have:=P.lA F
 have:=P.aO.chain.1
 unfold dD bS
 split<;> omega
lemma ah.oo:
  (∑i,bS t m (ab c (some i)).card (N+f (some i)))+
  (∑i,dD t m (ab c (some i)).card (N+f (some i)))≤8*((d+1)*a):=by
 rw [← Finset.sum_add_distrib]
 apply le_trans (Finset.sum_le_sum fun i _=> P.qD F i)
 rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,← mul_assoc,mul_comm _ 8,mul_assoc]
 exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right a (by have:=P.total; omega))
omit P F [Fintype I] in
lemma po (u:J→ Option I) (i:Option I):
  (ab u i).card=∑ j,if u j=i then 1 else 0:=by
 rw [ab,Finset.card_filter]
 congr 1
 funext j
 split_ifs<;> rfl
omit P F in
lemma gA (g:I→ℕ):
  Fintype.card (Σ i,Fin (g i))=∑ i,g i:=by simp [Fintype.card_sigma]
omit P F in
lemma iR (g:I→ℕ) (e:J≃Σ i,Fin (g i)) (i:I):
  (ab (fun j=>(e j).1) i).card=g i:=by
 rw [ab,Finset.card_filter,Equiv.sum_comp e (fun j=> if j.1=i then 1 else (0:ℕ)),
  Fintype.sum_sigma]
 simp [apply_ite Finset.card]
end Kb
namespace Kb
variable {W I:Type} [Fintype W] [Fintype I] {G:SimpleGraph W}
 [DecidableRel G.Adj] {x y:W} {U A B S T:Finset W} {c:W→ Option I}
 {d n r m p t a h z N k:ℕ}
 {j i:Option I} {f:Option I→ℕ} {J:Type} [Fintype J]
variable (P:ah G c d t m p a h z) (F:cl c d t m p N f)
include P F
lemma ah.xz (ht:t=1):
  ∃ (J:Type) (_inst:Fintype J) (src dst:J→ Option I),dg c d t m a N f src dst:=by
 let g (i:Option I):=bS t m (ab c i).card (N+f i)
 let b (i:Option I):=dD t m (ab c i).card (N+f i)
 have he (i):(ab c i).card+b i=N+f i+g i:=ly _ _ _ _
 have bY:∑ i,g i=∑ i,b i:=by
  have hh:=Finset.sum_congr (s₁:=Finset.univ) rfl fun i _=> he i
  simp only [Finset.sum_add_distrib,cn,Finset.sum_const,smul_eq_mul,Finset.card_univ,
   Fintype.card_option] at hh
  have eq:Fintype.card I+1=d+1:=by have:=P.total; omega
  rw [eq,F.order] at hh
  omega
 have lim:∑ i,g i≤8*((d+1)*a):=by
  have dd:=P.oo F
  change (∑i:I,g (some i))+(∑i:I,b (some i))≤_ at dd
  rw [Fintype.sum_option,Fintype.sum_option (f:=b)] at bY
  rw [Fintype.sum_option]
  by_cases h:g none=0
  ·omega
  have hb:b none=0:=by
   unfold b dD
   unfold g at h
   simp [bS,ht] at h ⊢
   omega
  omega
 let e:=Fintype.equivOfCardEq ((gA g).trans (bY.trans (gA b).symm))
 refine ⟨Σ i,Fin (g i),inferInstance,Sigma.fst,fun j=>(e j).1,?_,?_,?_,?_,?_⟩
 ·intro j hh
  have h₁:0< g j.1:=Nat.zero_lt_of_lt j.2.isLt
  have h₂:0< b (e j).1:=Nat.zero_lt_of_lt (e j).2.isLt
  change j.1=(e j).1 at hh
  rw [hh] at h₁
  simp [b,g,dD,bS,ht] at h₁ h₂
  omega
 ·intro i
  have hs:=iR g (Equiv.refl _) (some i)
  change (ab Sigma.fst (some i)).card=g (some i) at hs
  rw [hs,iR b e (some i)]
  exact he _
 ·intro i hi
  have hs:=iR g (Equiv.refl _) i
  change (ab Sigma.fst i).card=g i at hs
  rw [hs]
  exact lz (F.demand i hi)
 ·exact (gA g).le.trans lim
 ·omega
omit F P [Fintype I] in
lemma ok {K:Type} [Fintype K] (u:J→ Option I) (v:K→ Option I)
  (i:Option I):
  (ab (Sum.elim u v) i).card=(ab u i).card+(ab v i).card:=by
 simp only [po,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
 congr 2
omit F P in
lemma oh (g:I→ℕ) (i:I):
  (ab (fun j:Σ i,Fin (g i)=> some j.1) (some i)).card=g i:=by
 have hs:=iR g (Equiv.refl _) i
 have hc:ab (fun j:Σ i,Fin (g i)=> some j.1) (some i)=
   ab (fun j:Σ i,Fin (g i)=> j.1) i:=by ext; simp [ar]
 exact (congrArg Finset.card hc).trans hs
lemma ah.x0:
  ∃ (J:Type) (_inst:Fintype J) (src dst:J→ Option I),dg c d t m a N f src dst:=by
 by_cases ht:t=1
 ·exact P.xz F ht
 let g (i:I):=bS t m (ab c (some i)).card (N+f (some i))
 let b (i:I):=dD t m (ab c (some i)).card (N+f (some i))
 let J:=(Σ i,Fin (g i)) ⊕ (Σ i,Fin (b i))
 let u:J→ Option I:=Sum.elim (fun j=> some j.1) (fun _=> none)
 let v:J→ Option I:=Sum.elim (fun _=> none) (fun j=> some j.1)
 have hu (i):(ab u (some i)).card=g i:=by
  rw [ok,oh]
  simp [ab]
 have hv (i):(ab v (some i)).card=b i:=by
  rw [ok,oh]
  simp [ab]
 refine ⟨J,inferInstance,u,v,?_,?_,?_,?_,?_⟩
 ·rintro (j|j)<;> simp [u,v]
 ·intro i
  rw [hu,hv]
  exact ly _ _ _ _
 ·rintro (_|i) hi
  ·exact (ht hi).elim
  rw [hu]
  exact lz (F.demand _ hi)
 ·dsimp only [J]
  rw [Fintype.card_sum,gA,gA]
  exact P.oo F
 ·intro h i hi
  have bD:0< g i:=by simp [g,bS,h,hi]
  exact ⟨Sum.inl ⟨i,⟨0,bD⟩⟩,rfl,rfl⟩
end Kb
namespace Kb
structure b2 {W I J:Type} [Fintype W] (G:SimpleGraph W) [DecidableRel G.Adj]
  (c:W→ Option I) (t a:ℕ) (src:J→ Option I) (E:J→ Finset W):Prop where
 seed:∀ j,ak t (src j)=1→ b4 G c a (src j) 2 (E j)
 skip:∀ j,ak t (src j)≠1→ E j=∅
 disjoint:(Set.univ:Set J).PairwiseDisjoint E
variable {W I:Type} [Fintype W] [Fintype I] {G:SimpleGraph W}
 [DecidableRel G.Adj] {x y:W} {U A B S T:Finset W} {c:W→ Option I}
 {d n r m p t a h z N k:ℕ}
 {j i:Option I} {f:Option I→ℕ} {J:Type} [Fintype J]
variable {src dst:J→ Option I} {E:J→ Finset W} {K:Finset J} {D R Z:Finset W}
variable (P:ah G c d t m p a h z) (F:cl c d t m p N f)
 (L:dg c d t m a N f src dst)
include P L
lemma ah.xd (i:Option I) (hi:ak t i=1):
  ∃ E:↥(ab src i)→ Finset W,(∀j,b4 G c a i 2 (E j))∧
   (Set.univ:Set ↥(ab src i)).PairwiseDisjoint E:=by
 have hh:=L.eX i hi
 have hb:=(Finset.card_le_univ (ab src i)).trans L.length
 have hb':=P.aO.chain.2.2.2.1
 rw [mul_assoc] at hb'
 have:=P.aO.chain.2.2.2.2.1
 obtain ⟨E,he,hd⟩:=P.eX (i:=i) (k:=(ab src i).card)
  (by
    by_cases h₀:0<(ab src i).card
    ·have:=hh h₀; omega
    omega) hh
 let e:=Fintype.equivFinOfCardEq (Fintype.card_coe (ab src i))
 exact ⟨E ∘ e,fun j=> he _,fun _ _ _ _ ne=>
  hd (Set.mem_univ _) (Set.mem_univ _) (e.injective.ne ne)⟩
lemma ah.o8:∃ E,b2 G c t a src E:=by
 have each (i:Option I):∃ E:↥(ab src i)→ Finset W,
   (∀j,ak t i=1→ b4 G c a i 2 (E j))∧
   (∀j,ak t i≠1→ E j=∅)∧
   (Set.univ:Set ↥(ab src i)).PairwiseDisjoint E:=by
  by_cases hi:ak t i=1
  ·obtain ⟨E,he,hd⟩:=P.xd L i hi
   exact ⟨E,fun j _=> he j,fun _ h=>(h hi).elim,hd⟩
  exact ⟨fun _=>∅,fun _ h=>(hi h).elim,fun _ _=> rfl,fun _ _ _ _ _=> by simp⟩
 choose F h h' hd using each
 let j' (j:J):↥(ab src (src j)):=⟨j,ar.mpr rfl⟩
 let E (j:J):=F (src j) (j' j)
 have ai (j):E j⊆ab c (src j):=by
  by_cases he:ak t (src j)=1
  ·exact (h _ (j' j) he).sub
  rw [show E j=∅ from h' _ (j' j) he]
  exact Finset.empty_subset _
 refine ⟨E,fun j=> h _ (j' j),fun j=> h' _ (j' j),fun j _ k _ hn=>?_⟩
 apply Finset.disjoint_left.mpr
 intro v hv hw
 have he:=(ar.mp (ai j hv)).symm.trans (ar.mp (ai k hw))
 let q:↥(ab src (src j)):=⟨k,ar.mpr he.symm⟩
 have heq:E k=F (src j) q:=by
  dsimp only [E,j',q]
  congr 1
  ·exact he.symm
  ·exact Subtype.heq_iff_coe_eq (by simp [he]) |>.mpr rfl
 exact Finset.disjoint_left.mp (hd (src j) (Set.mem_univ (j' j)) (Set.mem_univ q)
  (fun e=> hn (congrArg Subtype.val e))) hv (heq ▸ hw)
omit L in
lemma ah.wP (i:Option I):0< ak t i:=by
 cases i with
 | some _=> exact Nat.succ_pos _
 | none=> exact P.last
include F in
lemma ah.k3 (i:Option I):
  (ab c i).card+(ab dst i).card=
   N*ak t i+f i+(ab src i).card:=by
 cases i with
 | some i=> simpa only [ak,mul_one] using L.gN i
 | none=>
  have he:=Finset.sum_congr (s₁:=Finset.univ) rfl fun i _=> L.gN i
  have h₁:=cn c
  have h₂:=cn src
  have h₃:=cn dst
  have h₄:=F.order
  rw [Fintype.sum_option] at h₁ h₂ h₃ h₄
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul] at he
  rw [← P.total,add_mul] at h₄
  rw [ak,mul_comm N t]
  omega
omit L P [Fintype I] in
lemma b2.card (b:b2 G c t a src E):
  (Finset.univ.biUnion E).card≤2*Fintype.card J:=by
 apply Finset.card_biUnion_le.trans
 have he (j:J) (_:j∈ Finset.univ):(E j).card≤2:=by
  by_cases hs:ak t (src j)=1
  ·exact (b.seed j hs).size.le
  simp [b.skip _ hs]
 simpa [mul_comm] using Finset.sum_le_sum he
omit L P [Fintype I] in
lemma b2.bX (b:b2 G c t a src E) (ht:2≤ t)
  (hr:R⊆ab c none):Disjoint R (Finset.univ.biUnion E):=by
 refine Finset.disjoint_left.mpr fun x hx he=>?_
 obtain ⟨j,_,hj⟩:=Finset.mem_biUnion.mp he
 by_cases hs:ak t (src j)=1
 ·have:=(ar.mp ((b.seed j hs).sub hj)).symm.trans (ar.mp (hr hx))
  rw [this,ak] at hs
  omega
 simp [b.skip _ hs] at hj
end Kb
namespace Kb
def row {I:Type} (t:ℕ) (i j k:Option I):=
 ak t k+(if i=k then 1 else 0) - (if j=k then 1 else 0)
variable {W I:Type} [Fintype W] [Fintype I] {G:SimpleGraph W}
 [DecidableRel G.Adj] {x y:W} {U A B S T:Finset W} {c:W→ Option I}
 {d n r m p t a h z N k:ℕ}
 {j i:Option I} {f:Option I→ℕ} {J:Type} [Fintype J]
variable {src dst:J→ Option I} {E:J→ Finset W} {K:Finset J} {D R Z:Finset W}
variable (P:ah G c d t m p a h z) (F:cl c d t m p N f)
 (L:dg c d t m a N f src dst)
include P
lemma ah.iM (i j k:Option I):
  row t i j k+(if j=k then 1 else 0)=ak t k+(if i=k then 1 else 0):=by
 apply Nat.sub_add_cancel
 have:=P.wP k
 split_ifs<;> omega
lemma ah.iN (i j:Option I):∑ k,row t i j k=d+1:=by
 have hh:=Finset.sum_congr (s₁:=Finset.univ) rfl fun k _=> P.iM i j k
 simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,kB] at hh
 have:=P.total
 omega
lemma ah.lD (hne:i≠j)
  (hs:b4 G c a i (ak t i+1) U) (ha:A.card≤ h):
  ∃ T:Finset W,U⊆T∧G.IsNClique (d+1) T∧
   (∀x∈ T,x∈ U∨x∉A∧x∉aJ G c a)∧aj c T=row t i j:=by
 have hl (k):aj c U k≤ row t i j k∧
   (row t i j k≤ ak t k∨aj c U k=row t i j k):=by
  rw [hs.cH]
  have:=P.iM i j k
  by_cases hi:i=k
  ·subst k
   simp [Ne.symm hne] at this
   simp [this]
  simp [hi] at this ⊢
  omega
 obtain ⟨T,hu,hcl,aW,he⟩:=P.eo (P.iN i j).le ha hs.clique hs.safe
  (fun k=>(hl k).1) fun k=>(hl k).2
 have hk:=funext he
 exact ⟨T,hu,(G.isNClique_iff).mpr ⟨hcl,by rw [← eQ c,hk,P.iN]⟩,aW,hk⟩
lemma ah.k6 (hs:b4 G c a none k U)
  (hk:k≤ t) (ha:A.card≤ h):
  ∃ T:Finset W,U⊆T∧G.IsNClique (d+1) T∧
   (∀x∈ T,x∈ U∨x∉A∧x∉aJ G c a)∧aj c T=ak t:=by
 have he:∑ i:Option I,ak t i=d+1:=(kB t).trans P.total
 have hl (i:Option I):aj c U i≤ ak t i:=by
  rw [hs.cH]
  cases i<;> simp [ak,hk]
 obtain ⟨T,hu,hcl,aW,he'⟩:=P.eo he.le ha hs.clique hs.safe hl (fun _=> Or.inl le_rfl)
 have hh:=funext he'
 exact ⟨T,hu,G.isNClique_iff.mpr ⟨hcl,by rw [← eQ c,hh,he]⟩,aW,hh⟩
omit [Fintype J] in
lemma ah.qv (book:b2 G c t a src E)
  {dst:J→ Option I} (u:J) (hne:src u≠dst u) (ha:A.card≤ h):
  ∃ T:Finset W,E u⊆T∧G.IsNClique (d+1) T∧
   (∀x∈ T,x∈ E u∨x∉A∧x∉aJ G c a)∧
   aj c T=row t (src u) (dst u):=by
 by_cases hs:ak t (src u)=1
 ·apply P.lD hne _ ha
  rw [hs]
  exact book.seed u hs
 have hi:src u=none:=by
  cases e:src u with
  | none=> rfl
  | some _=> simp [e,ak] at hs
 rw [book.skip u hs,hi]
 rw [hi] at hs hne
 have ht:=P.last
 rw [ak] at hs
 obtain ⟨S,hS,aW⟩:=P.xP ha (by omega)
 obtain ⟨hcl,hc⟩:=G.isNClique_iff.mp hS
 have ud:b4 G c a none (ak (I:=I) t none+1) S:=
  ⟨fun _ hx=> ar.mpr (aW _ hx).1,hc,hcl,
   fun x hx _ he=>((aW x hx).2.2 he).elim⟩
 obtain ⟨T,_,g9,hf,hl⟩:=P.lD hne ud ha
 exact ⟨T,Finset.empty_subset _,g9,fun x hx=> Or.inr ((hf x hx).elim
  (fun h=>(aW x h).2) id),hl⟩
end Kb
namespace Kb
structure bm {W:Type} (G:SimpleGraph W) (r n:ℕ) (U:Finset W):Prop where
 size:U.card=n*r
 ff:bF G U r n
variable {W I:Type} [Fintype W] [Fintype I] {G:SimpleGraph W}
 [DecidableRel G.Adj] {x y:W} {U A B S T:Finset W} {c:W→ Option I}
 {d n r m p t a h z N k:ℕ}
 {j i:Option I} {f:Option I→ℕ} {J:Type} [Fintype J]
variable {src dst:J→ Option I} {E:J→ Finset W} {K:Finset J} {D R Z:Finset W}
omit [Fintype W] [DecidableRel G.Adj] in
lemma bm.join (b:bm G (d+1) k U) (e:bm G (d+1) n S)
  (hd:Disjoint U S):bm G (d+1) (k+n) (U∪S):=by
 have hc:(U∪S).card=(k+n)*(d+1):=by
  rw [Finset.card_union_of_disjoint hd,b.size,e.size,add_mul]
 obtain ⟨Q,hq,hQ,h₁⟩:=b.ff
 obtain ⟨R,hr,hR,h₂⟩:=e.ff
 have h₃ (C) (hC:C∈ Q) (T) (hT:T∈ R):Disjoint C T:=
  hd.mono (hQ _ hC).1 (hR _ hT).1
 have h₄:Disjoint Q R:=by
  apply Finset.disjoint_left.mpr
  intro C h H
  have he:=disjoint_self.mp (h₃ C h C H)
  have:=(hQ _ h).2.card_eq
  simp [he] at this
 refine ⟨hc,Q∪R,by rw [Finset.card_union_of_disjoint h₄,hq,hr],?_,?_⟩
 ·intro C hC
  rcases Finset.mem_union.mp hC with h|h
  ·exact ⟨(hQ _ h).1.trans Finset.subset_union_left,(hQ _ h).2⟩
  ·exact ⟨(hR _ h).1.trans Finset.subset_union_right,(hR _ h).2⟩
 rw [Finset.coe_union]
 exact h₁.union h₂ fun i hi j hj _=> h₃ i hi j hj
omit [Fintype W] [DecidableRel G.Adj] in
lemma gy (h:G.IsNClique r T):bm G r 1 T:=by
 refine ⟨by rw [one_mul,h.card_eq],{T},Finset.card_singleton _,?_,?_⟩
 ·simpa using h
 simp
omit [Fintype W] [Fintype I] in
lemma gk (c:W→ Option I) (hd:Disjoint U T) (i:Option I):
  aj c (U∪T) i=aj c U i+aj c T i:=by
 unfold aj
 rw [Finset.filter_union,Finset.card_union_of_disjoint
  (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
omit [Fintype W] [Fintype I] [Fintype J] [DecidableRel G.Adj] in
lemma k4 {b:J→ Option I→ℕ} (he:(K:Set J).PairwiseDisjoint E)
  (hs:K.biUnion E⊆Z) (hb:Z.card+K.card*(d+1)≤ h)
  (fill:∀ j∈ K,∀ A:Finset W,A.card≤ h→
   ∃ T:Finset W,E j⊆T∧G.IsNClique (d+1) T∧
    (∀x∈ T,x∈ E j∨x∉A)∧aj c T=b j):
  ∃ U,bm G (d+1) K.card U∧K.biUnion E⊆U∧
   (∀x∈ U,x∈ K.biUnion E∨x∉Z)∧∀ i,aj c U i=∑ j∈ K,b j i:=by
 induction K using Finset.induction_on with
 | empty=>
  refine ⟨∅,⟨by simp,∅,rfl,by simp,by simp⟩,by simp,by simp,by simp [aj]⟩
 | @insert j K hj ih=>
  rw [Finset.card_insert_of_notMem hj,add_mul,one_mul] at hb
  have hK:=Finset.subset_insert j K
  have hj':=Finset.mem_insert_self j K
  rw [Finset.biUnion_insert] at hs
  obtain ⟨U,hu,ai,aW,hl⟩:=ih (fun _ hx _ hy hn=> he (hK hx) (hK hy) hn)
   (Finset.subset_union_right.trans hs) (by omega) (fun j hj=> fill j (hK hj))
  have bv:=hu.size
  obtain ⟨T,ht,hcl,ha,htl⟩:=fill j hj' (Z∪U)
   (le_trans (Finset.card_union_le _ _) (by omega))
  have hd:Disjoint (E j) (K.biUnion E):=
   (Finset.disjoint_biUnion_right _ _ _).mpr fun i hi=>
    he hj' (hK hi) (by rintro rfl; contradiction)
  have hd':Disjoint U T:=by
   refine Finset.disjoint_left.mpr fun x hx hx'=>?_
   have h:=(ha x hx').resolve_right fun h=> h (Finset.mem_union_right _ hx)
   exact (aW x hx).elim (Finset.disjoint_left.mp hd h)
    (fun hh=> hh (hs (Finset.mem_union_left _ h)))
  rw [Finset.card_insert_of_notMem hj,Finset.biUnion_insert]
  refine ⟨U∪T,hu.join (gy hcl) hd',Finset.union_subset
   (ht.trans Finset.subset_union_right) (ai.trans Finset.subset_union_left),?_,?_⟩
  ·intro x hx
   rcases Finset.mem_union.mp hx with hx|hx
   ·exact (aW _ hx).imp_left (Finset.mem_union_right _)
   exact (ha _ hx).imp (Finset.mem_union_left _) fun h h'=> h (Finset.mem_union_left _ h')
  ·intro i
   rw [gk c hd',hl,htl,Finset.sum_insert hj,add_comm]
end Kb
namespace Kb
def gB (d a j h:ℕ):=2*j+3+2*a+(a+j+1)*(d+1)≤ h
variable {W I:Type} [Fintype W] [Fintype I] {G:SimpleGraph W}
 [DecidableRel G.Adj] {x y:W} {U A B S T:Finset W} {c:W→ Option I}
 {d n r m p t a h z N k:ℕ}
 {j i:Option I} {f:Option I→ℕ} {J:Type} [Fintype J]
variable {src dst:J→ Option I} {E:J→ Finset W} {K:Finset J} {D R Z:Finset W}
variable (P:ah G c d t m p a h z) (F:cl c d t m p N f)
 (L:dg c d t m a N f src dst)
omit [Fintype I] [Fintype J] in
lemma b4.singleton (hx:c x=none):b4 G c a none 1 {x}:=by
 refine ⟨Finset.singleton_subset_iff.mpr (ar.mpr hx),rfl,?_,?_⟩
 ·simp
 intro u hu _ _ v hv _
 exact (Finset.mem_singleton.mp hv).trans (Finset.mem_singleton.mp hu).symm
include P L in
lemma ah.lp:gB d a (Fintype.card J) h:=by
 have hs:=P.aO.space
 rw [mul_assoc] at hs
 have hd:1≤ d+1:=by omega
 have ha:=P.aO.chain.1
 have h₁:=Nat.le_mul_of_pos_left a hd
 have h₂:=Nat.le_mul_of_pos_left ((d+1)*a) hd
 have h₃:=L.length
 have h₄:=Nat.mul_le_mul_left (d+1) h₃
 rw [mul_left_comm] at h₄
 have h₅:=Nat.le_mul_of_pos_right (d+1) ha
 rw [gB,mul_comm (a+_+1),mul_add,mul_add,mul_one]
 omega
include P F in
lemma ah.pV (he:aj c D=f):D.card≤ a:=by
 rw [← eQ c,he]
 exact F.small.trans P.aO.step
include L P F in
lemma ah.i2 (b:b2 G c t a src E) (hr:R.card≤3):
  (Finset.univ.biUnion E∪R).card+∑ i,f i≤ h:=by
 have:=(Finset.card_union_le _ _).trans (Nat.add_le_add b.card hr)
 have hh:=P.lp L
 unfold gB at hh
 have:=F.small.trans P.aO.step
 omega
include P in
lemma ah.pM (hs:S⊆ab c none) (hs':S⊆Z)
  (hb:Z.card+S.card*(d+1)≤ h):
  ∃ U,bm G (d+1) S.card U∧S⊆U∧(∀x∈ U,x∈ S∨x∉Z)∧
   ∀ i,aj c U i=S.card*ak t i:=by
 let E (x:W):Finset W:={x}
 have he:(S:Set W).PairwiseDisjoint E:=by
  intro x _ y _ h
  simp [E,h]
 have hu:S.biUnion E=S:=by ext; simp [E]
 have hh:=k4 (c:=c) (G:=G) (b:=fun _=> ak t) he
  (hu.le.trans hs') hb (by
   intro j hj A ha
   obtain ⟨T,h₁,h₂,h₃,h₄⟩:=P.k6 (b4.singleton (ar.mp (hs hj))) P.last ha
   exact ⟨T,h₁,h₂,fun x hx=>(h₃ x hx).imp_right And.left,h₄⟩)
 simpa only [hu,Finset.sum_const,smul_eq_mul] using hh
include P L in
lemma ah.pL (b:b2 G c t a src E) (hs:K.biUnion E⊆Z)
  (hb:Z.card+K.card*(d+1)≤ h):
  ∃ U,bm G (d+1) K.card U∧K.biUnion E⊆U∧
   (∀x∈ U,x∈ K.biUnion E∨x∉Z)∧
   ∀ i,aj c U i+aj dst K i=K.card*ak t i+aj src K i:=by
 obtain ⟨U,hu,he,aW,hl⟩:=k4 (c:=c) (G:=G)
  (b:=fun j=> row t (src j) (dst j)) (fun i _ j _ h=>
   b.disjoint (Set.mem_univ i) (Set.mem_univ j) h) hs hb
  (by
   intro j _ A ha
   obtain ⟨T,h₁,h₂,h₃,h₄⟩:=P.qv b j (L.distinct j) ha
   exact ⟨T,h₁,h₂,fun x hx=>(h₃ x hx).imp_right And.left,h₄⟩)
 refine ⟨U,hu,he,aW,fun i=>?_⟩
 have hh:=Finset.sum_congr (s₁:=K) rfl fun j _=> P.iM (src j) (dst j) i
 rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,
  ← hl,← Finset.sum_filter,← Finset.sum_filter] at hh
 simpa [aj] using hh
end Kb
namespace Kb
structure dO {W I J:Type} [Fintype W] (G:SimpleGraph W) [DecidableRel G.Adj]
  (c:W→ Option I) (d t a h:ℕ) (src dst:J→ Option I) (E:J→ Finset W)
  (K:Finset J) (D R U:Finset W) (k:ℕ):Prop where
 tiles:bm G (d+1) k U
 aP:D.card+U.card+R.card+(d+1)≤ h
 bX:Disjoint U D
 spare:Disjoint U R
 ce:∀ j∉K,Disjoint U (E j)
 clear:∀ x∈ ab c none,x∉U→ x∉D→ x∉R→ x∉aJ G c a
 equation:∀ i,aj c U i+aj dst K i=k*ak t i+aj src K i
variable {W I:Type} [Fintype W] [Fintype I] {G:SimpleGraph W}
 [DecidableRel G.Adj] {x y:W} {U A B S T:Finset W} {c:W→ Option I}
 {d n r m p t a h z N k:ℕ}
 {j i:Option I} {f:Option I→ℕ} {J:Type} [Fintype J]
variable {src dst:J→ Option I} {E:J→ Finset W} {K:Finset J} {D R Z:Finset W}
variable (P:ah G c d t m p a h z) (F:cl c d t m p N f)
 (L:dg c d t m a N f src dst)
omit [Fintype I] [Fintype J] in
lemma b2.kJ (b:b2 G c t a src E) {j:J} (hj:j∉K):
  Disjoint (K.biUnion E) (E j):=
 Disjoint.symm ((Finset.disjoint_biUnion_right _ _ _).mpr fun i hi=>
  b.disjoint (Set.mem_univ j) (Set.mem_univ i) (fun e=> hj (e.symm ▸ hi)))
include P F L
lemma ah.ky (b:b2 G c t a src E) (hr:R.card≤3)
  (hs:Disjoint R (Finset.univ.biUnion E)) (hd:Disjoint D (Finset.univ.biUnion E∪R))
  (he:aj c D=f) (hk:∀ j∉K,src j≠none):
  ∃ U k,dO G c d t a h src dst E K D R U k:=by
 let Z:=Finset.univ.biUnion E∪R∪D
 let C:=(ab c none∩aJ G c a) \ Z
 have hD:=P.pV F he
 have hC:=(Finset.card_le_card (show C⊆aJ G c a from
  Finset.sdiff_subset.trans Finset.inter_subset_right)).trans P.rare
 have hZ:Z.card≤2*Fintype.card J+3+a:=
  (Finset.card_union_le _ _).trans (Nat.add_le_add
   ((Finset.card_union_le _ _).trans (Nat.add_le_add b.card hr)) hD)
 have hB:=P.lp L
 rw [gB,add_mul,add_mul,one_mul] at hB
 have hK:=Nat.mul_le_mul_right (d+1) (Finset.card_le_univ K)
 have hb:=Nat.mul_le_mul_right (d+1) hC
 obtain ⟨A,hA,hc,ha,hl⟩:=P.pM (S:=C)
  (Finset.sdiff_subset.trans Finset.inter_subset_left) (Z:=Z∪C)
  Finset.subset_union_right ((Nat.add_le_add_right (Finset.card_union_le _ _) _).trans (by omega))
 have haf:Disjoint A Z:=by
  refine Finset.disjoint_left.mpr fun x hx hx'=>?_
  exact (ha x hx).elim (fun hh=>(Finset.mem_sdiff.mp hh).2 hx')
   fun hh=> hh (Finset.mem_union_left _ hx')
 have c1:Finset.univ.biUnion E⊆Z:=Finset.subset_union_left.trans Finset.subset_union_left
 have ai:K.biUnion E⊆Z:=
  (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ K)).trans c1
 have ha':=hA.size
 obtain ⟨T,hT,ht,hn,hl'⟩:=P.pL L b (ai.trans (Finset.subset_union_left (s₂:=A)))
  ((Nat.add_le_add_right (Finset.card_union_le _ _) _).trans (by omega))
 have hd':Disjoint A T:=by
  refine Finset.disjoint_left.mpr fun x hx hx'=>?_
  exact (hn x hx').elim (fun he=> Finset.disjoint_left.mp haf hx (ai he))
   fun hh=> hh (Finset.mem_union_right _ hx)
 have a6 (Y:Finset W) (hy:Y⊆Z) (he:Disjoint (K.biUnion E) Y):
   Disjoint (A∪T) Y:=by
  refine Finset.disjoint_union_left.mpr ⟨haf.mono_right hy,Finset.disjoint_left.mpr ?_⟩
  intro x hx hx'
  exact (hn x hx).elim (fun he'=> Finset.disjoint_left.mp he he' hx')
   fun hh=> hh (Finset.mem_union_left _ (hy hx'))
 have mR:K.biUnion E⊆Finset.univ.biUnion E:=
  Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ K)
 refine ⟨A∪T,C.card+K.card,hA.join hT hd',?_,
  a6 D Finset.subset_union_right (hd.symm.mono_left (mR.trans Finset.subset_union_left)),
  a6 R (Finset.subset_union_right.trans Finset.subset_union_left) (hs.symm.mono_left mR),
  fun j hj=> a6 _ ((Finset.subset_biUnion_of_mem E (Finset.mem_univ j)).trans c1)
   (b.kJ hj),?_,?_⟩
 ·rw [Finset.card_union_of_disjoint hd',ha',hT.size]
  omega
 ·intro x hx hx' hD' hR' hex
  have hh:x∈ Z:=by
   by_contra h
   exact hx' (Finset.mem_union_left _ (hc (Finset.mem_sdiff.mpr
    ⟨Finset.mem_inter.mpr ⟨hx,hex⟩,h⟩)))
  have hE:=((Finset.mem_union.mp ((Finset.mem_union.mp hh).resolve_right hD')).resolve_right hR')
  obtain ⟨j,_,hj⟩:=Finset.mem_biUnion.mp hE
  have hj':j∉K:=fun h=> hx' (Finset.mem_union_right _ (ht (Finset.mem_biUnion.mpr ⟨j,h,hj⟩)))
  by_cases hq:ak t (src j)=1
  ·exact hk _ hj' ((ar.mp ((b.seed _ hq).sub hj)).symm.trans (ar.mp hx))
  simp [b.skip _ hq] at hj
 ·intro i
  rw [gk c hd',hl,add_mul,add_assoc,hl',add_assoc]
end Kb
namespace Kb
open Ks.b3
structure db {W I:Type} [Fintype W] (G:SimpleGraph W) [DecidableRel G.Adj]
  (c:W→ Option I) (d t a h N:ℕ) (D U:Finset W) (k:ℕ):Prop where
 tiles:bm G (d+1) k U
 bX:Disjoint U D
 aP:D.card+U.card≤ h
 count:∀ i,(ab c i \ (U∪D)).card+k*ak t i=N*ak t i
 clean:∀ x∈ ab c none \ (U∪D),x∉aJ G c a
 paired:t=2→ bA Gᶜ (ab c none \ (U∪D))
variable {W I:Type} [Fintype W] [Fintype I] {G:SimpleGraph W}
 [DecidableRel G.Adj] {x y:W} {U A B S T:Finset W} {c:W→ Option I}
 {d n r m p t a h z N k:ℕ}
 {j i:Option I} {f:Option I→ℕ} {J:Type} [Fintype J]
variable {src dst:J→ Option I} {E:J→ Finset W} {K:Finset J} {D R Z:Finset W}
variable (P:ah G c d t m p a h z) (F:cl c d t m p N f)
 (L:dg c d t m a N f src dst)
 (b:b2 G c t a src E) (V:dO G c d t a h src dst E K D R U k)
omit [Fintype I] in
lemma os (c:W→ Option I) (hd:Disjoint U D) (i):
  (ab c i \ (U∪D)).card+(aj c U i+aj c D i)=(ab c i).card:=by
 rw [← gk c hd,cH,Finset.inter_comm]
 exact Finset.card_sdiff_add_card_inter _ _
omit [Fintype I] in
lemma gl (c:W→ Option I) (i):aj c Finset.univ i=(ab c i).card:=by
 rw [cH,Finset.univ_inter]
include P F L in
lemma ah.i7 (he:aj c D=f) (hd:Disjoint U D)
  (eq:∀ i,aj c U i+(ab dst i).card=k*ak t i+(ab src i).card) (i):
  (ab c i \ (U∪D)).card+k*ak t i=N*ak t i:=by
 have hh:=os c hd i
 rw [he] at hh
 have:=eq i
 have:=P.k3 F L i
 omega
omit [Fintype I] in
lemma vd (c:W→ Option I) (hT:T∩ab c none={x}) (U D:Finset W):
  ab c none \ (U∪T∪D)=(ab c none \ (U∪D)).erase x:=by
 ext y
 simp only [Finset.mem_sdiff,Finset.mem_erase,Finset.mem_union]
 have hy:=Finset.ext_iff.mp hT y
 rw [Finset.mem_inter,Finset.mem_singleton] at hy
 tauto
omit [Fintype I] in
lemma v7 (c:W→ Option I) (hx:x∈ T) (he:c x=none)
  (ht:aj c T none=1):T∩ab c none={x}:=by
 apply Finset.eq_of_subset_of_card_le _ _
 ·intro y hy
  have be:=Finset.mem_inter.mpr ⟨hx,ar.mpr he⟩
  rw [cH] at ht
  obtain ⟨v,hv⟩:=Finset.card_eq_one.mp ht
  rw [hv] at hy be
  exact (Finset.mem_singleton.mp be).symm ▸ hy
 rw [cH] at ht
 simp [ht]
omit [Fintype J] in
include P V in
lemma ah.nF (ht:t=2):
  2*m+2≤(ab c none \ (U∪D)).card+4*h:=by
 have hh:=P.kl
 rw [ht] at hh
 have:=V.aP
 have:=P.ck.1
 have:=Finset.le_card_sdiff (U∪D) (ab c none)
 have:=Finset.card_union_le U D
 omega
include P F L in
lemma ah.jd (V:dO G c d t a h src dst E Finset.univ D R U k)
  (he:aj c D=f) (i):
  (ab c i \ (U∪D)).card+k*ak t i=N*ak t i:=by
 apply P.i7 F L he V.bX _ i
 intro j
 simpa only [gl] using V.equation j
include P F L in
lemma ah.wq {u:J}
  (V:dO G c d t a h src dst E (Finset.univ.erase u) D R U k)
  (he:aj c D=f) (ht:t=2) (h₁:src u≠none) (h₂:dst u=none):
  Odd (ab c none \ (U∪D)).card:=by
 have hh:=os c V.bX none
 rw [he] at hh
 have ht':ak (I:=I) t none=2:=ht
 have ho:=P.k3 F L none
 have hv:=V.equation none
 have hm (g:J→ Option I):(ab g none).card=
   aj g (Finset.univ.erase u) none+if g u=none then 1 else 0:=by
  rw [← gl,← iu g (Finset.notMem_erase u Finset.univ) _,Finset.insert_erase
   (Finset.mem_univ u)]
 rw [hm src,hm dst,ht',if_pos h₂,if_neg h₁] at ho
 rw [ht'] at hv
 exact ⟨N-k-1,by omega⟩
end Kb
namespace Kb
open Ks.b3
variable {W I:Type} [Fintype W] [Fintype I] {G:SimpleGraph W}
 [DecidableRel G.Adj] {x y:W} {U A B S T:Finset W} {c:W→ Option I}
 {d n r m p t a h z N k:ℕ}
 {j i:Option I} {f:Option I→ℕ} {J:Type} [Fintype J]
variable {src dst:J→ Option I} {E:J→ Finset W} {K:Finset J} {D R Z:Finset W}
variable (P:ah G c d t m p a h z) (F:cl c d t m p N f)
 (L:dg c d t m a N f src dst)
 (b:b2 G c t a src E) (V:dO G c d t a h src dst E K D R U k)
include P
lemma ah.pA (ht:t=2) (hi:i≠none)
  (se:b4 G c a i 2 S) (he:c x=none) (hg:x∉aJ G c a)
  (hn:∀ y∈ S,G.Adj x y) (ha:A.card≤ h):
  ∃ T,G.IsNClique (d+1) T∧T∩ab c none={x}∧aj c T=row t i none∧
   (∀v∈ T,v=x∨v∈ S∨v∉A):=by
 have hx:x∉S:=fun h=>(hn x h).ne rfl
 have hcl:G.IsClique (insert x S:Finset W):=by
  rw [Finset.coe_insert]
  exact se.clique.insert fun y hy _=> hn y hy
 have hs:dx G c a (insert x S):=
  se.safe.gV fun y hy hy'=>(Finset.mem_insert.mp hy).resolve_left fun e=> hg (e ▸ hy')
 have hl (j):aj c (insert x S) j≤ row t i none j∧
   (row t i none j≤ ak t j∨aj c (insert x S) j=row t i none j):=by
  rw [iu c hx,se.cH,he]
  cases j with
  | none=> simp [row,ak,ht,hi]
  | some j=> by_cases hh:i=some j<;> simp [row,ak,hh]
 obtain ⟨T,hu,hT,aW,hl'⟩:=P.eo (P.iN i none).le ha hcl hs
  (fun j=>(hl j).1) fun j=>(hl j).2
 have hh:=funext hl'
 refine ⟨T,G.isNClique_iff.mpr ⟨hT,by rw [← eQ c,hh,P.iN]⟩,
  v7 c (hu (Finset.mem_insert_self _ _)) he ?_,hh,?_⟩
 ·rw [hh]
  simp [row,ak,hi,ht]
 ·intro v hv
  rcases aW v hv with h|h
  ·exact (Finset.mem_insert.mp h).imp_right Or.inl
  exact Or.inr (Or.inr h.1)
include L F b in
lemma ah.qz (ht:t=2) {u:J} (hi:src u≠none) (hj:dst u=none)
  (hd:Disjoint D (Finset.univ.biUnion E∪∅)) (he:aj c D=f):
  ∃ U k,db G c d t a h N D U k:=by
 have hk (j) (hm:j∉Finset.univ.erase u):src j≠none:=by
  have hh:j=u:=by simpa using hm
  exact hh.symm ▸ hi
 obtain ⟨U,k,V⟩:=P.ky F L b (by simp) (by simp) hd he hk
 have ho:=P.wq F L V he ht hi hj
 have hs:ak t (src u)=1:=by
  cases e:src u with
  | none=> exact (hi e).elim
  | some i=> rfl
 have se:=b.seed u hs
 obtain ⟨x,hx,had⟩:=P.wF ht Finset.sdiff_subset
  (le_trans (by omega) (P.nF V ht)) ho
  (S:=E u) (fun _ hy h=> hi ((ar.mp (se.sub hy)).symm.trans h)) se.size
 obtain ⟨hm,nf⟩:=d3.mp hx
 obtain ⟨hxc,hn⟩:=Finset.mem_sdiff.mp hm
 have hg:=V.clear x hxc (fun h=> hn (Finset.mem_union_left _ h))
  (fun h=> hn (Finset.mem_union_right _ h)) (by simp)
 have ha:(U∪D).card≤ h:=
  (Finset.card_union_le _ _).trans (by have:=V.aP; omega)
 obtain ⟨T,hT,hl,hlt,aW⟩:=P.pA ht hi se (ar.mp hxc) hg had ha
 have eu:=V.ce u (Finset.notMem_erase _ _)
 have ed:Disjoint D (E u):=hd.mono_right ((Finset.subset_biUnion_of_mem E
  (Finset.mem_univ _)).trans Finset.subset_union_left)
 have a6:Disjoint (U∪D) T:=by
  refine Finset.disjoint_right.mpr fun y hy hu=>?_
  rcases aW y hy with rfl|h|h
  ·exact hn hu
  ·exact Finset.disjoint_right.mp (Finset.disjoint_union_left.mpr ⟨eu,ed⟩) h hu
  exact h hu
 obtain ⟨hu,hd'⟩:=Finset.disjoint_union_left.mp a6
 have hdu:=Finset.disjoint_union_left.mpr ⟨V.bX,hd'.symm⟩
 refine ⟨U∪T,k+1,V.tiles.join (gy hT) hu,hdu,?_,
  P.i7 F L he hdu ?_,?_,fun _=> by rw [vd c hl]; exact nf⟩
 ·rw [Finset.card_union_of_disjoint hu,hT.card_eq]
  have:=V.aP
  omega
 ·intro i
  have hv:=V.equation i
  have hem (g:J→ Option I):(ab g i).card=
    aj g (Finset.univ.erase u) i+if g u=i then 1 else 0:=by
   rw [← gl,← iu g (Finset.notMem_erase u Finset.univ) _,Finset.insert_erase
    (Finset.mem_univ u)]
  rw [gk c hu,hlt,hem dst,hem src,hj,add_mul,one_mul]
  have:=P.iM (src u) none i
  omega
 ·intro y hy
  obtain ⟨hm,hn⟩:=Finset.mem_sdiff.mp hy
  exact V.clear y hm (fun hy=> hn (Finset.mem_union_left _ (Finset.mem_union_left _ hy)))
   (fun hy=> hn (Finset.mem_union_right _ hy)) (by simp)
end Kb
namespace Kb
open Ks.b3
variable {W I:Type} [Fintype W] [Fintype I] {G:SimpleGraph W}
 [DecidableRel G.Adj] {x y:W} {U A B S T:Finset W} {c:W→ Option I}
 {d n r m p t a h z N k:ℕ}
 {j i:Option I} {f:Option I→ℕ} {J:Type} [Fintype J]
variable {src dst:J→ Option I} {E:J→ Finset W} {K:Finset J} {D R Z:Finset W}
variable (P:ah G c d t m p a h z) (F:cl c d t m p N f)
 (L:dg c d t m a N f src dst)
 (b:b2 G c t a src E) (V:dO G c d t a h src dst E K D R U k)
variable {u v w:W}
omit [Fintype I] in
lemma dL.bi (b:dL G c a h u v w):
  ({u,v,w}:Finset W)⊆ab c none∧({u,v,w}:Finset W).card≤3:=by
 refine ⟨Finset.insert_subset (ar.mpr b.aV) (Finset.insert_subset
  (ar.mpr b.left) (Finset.singleton_subset_iff.mpr (ar.mpr b.right))),?_⟩
 exact (Finset.card_insert_le _ _).trans (by rw [Finset.card_pair b.diff])
omit [Fintype I] in
lemma nZ (he:G.Adj u v) (hu:c u=none) (hv:c v=none)
  (hg:v∉aJ G c a):b4 G c a none 2 {u,v}:=by
 have hm:=ar.mpr hu
 have hn:=ar.mpr hv
 refine ⟨Finset.insert_subset hm (Finset.singleton_subset_iff.mpr hn),
  Finset.card_pair he.ne,?_,(kI hm hn he (Or.inr (Or.inr hg))).2⟩
 rw [Finset.coe_insert,Finset.coe_singleton]
 exact SimpleGraph.isClique_pair.mpr fun _=> he
include P F L
lemma ah.pc (ht:t=2) (hr:dL G c a h u v w)
  (V:dO G c d t a h src dst E Finset.univ D {u,v,w} U k)
  (hd:Disjoint D (Finset.univ.biUnion E∪{u,v,w})) (he:aj c D=f):
  ∃ x,b4 G c a none 2 {u,x}∧Disjoint (U∪D) {u,x}∧
   bA Gᶜ ((ab c none \ (U∪D)).erase u |>.erase x):=by
 let A:=ab c none \ (U∪D)
 have ha:({u,v,w}:Finset W)⊆A:=by
  refine fun x hx=> Finset.mem_sdiff.mpr ⟨hr.bi.1 hx,fun h=>?_⟩
  exact (Finset.mem_union.mp h).elim (Finset.disjoint_right.mp V.spare hx)
   (Finset.disjoint_right.mp hd (Finset.mem_union_right _ hx))
 have hu:=ha (by simp:u∈({u,v,w}:Finset W))
 have hv:=ha (by simp:v∈({u,v,w}:Finset W))
 have hw:=ha (by simp:w∈({u,v,w}:Finset W))
 have hm:=P.jd F L V he none
 rw [ak,ht] at hm
 have hl:=P.nF V ht
 have hh:=Finset.card_erase_add_one hu
 change A.card+k*2=_ at hm
 change 2*m+2≤ A.card+_ at hl
 have ho:Odd (A.erase u).card:=⟨N-k-1,by omega⟩
 have eO:2*m+1≤(A.erase u).card+4*h:=by omega
 have hor:=P.v9 ht ((Finset.erase_subset u A).trans Finset.sdiff_subset)
  eO ho (Finset.mem_erase.mpr ⟨hr.edge_left.ne.symm,hv⟩)
  (Finset.mem_erase.mpr ⟨hr.edge_right.ne.symm,hw⟩) hr.diff hr.few
 have dis (x) (hx:x∈ A):Disjoint (U∪D) ({u,x}:Finset W):=by
  refine Finset.disjoint_right.mpr fun y hy=>?_
  rcases Finset.mem_insert.mp hy with rfl|h
  ·exact (Finset.mem_sdiff.mp hu).2
  rw [Finset.mem_singleton.mp h]
  exact (Finset.mem_sdiff.mp hx).2
 rcases hor with hv'|hw'
 ·exact ⟨v,nZ hr.edge_left hr.aV hr.left hr.good_left,dis v hv,(d3.mp hv').2⟩
 exact ⟨w,nZ hr.edge_right hr.aV hr.right hr.good_right,dis w hw,(d3.mp hw').2⟩
include b in
lemma ah.xp (ht:t=2) (hr:dL G c a h u v w)
  (hd:Disjoint D (Finset.univ.biUnion E∪{u,v,w})) (he:aj c D=f):
  ∃ U k,db G c d t a h N D U k:=by
 obtain ⟨U,k,V⟩:=P.ky F L b hr.bi.2 (b.bX ht.ge hr.bi.1) hd he
  (K:=Finset.univ) (by simp)
 obtain ⟨x,hx,a6,nf⟩:=P.pc F L ht hr V hd he
 have ha:(U∪D).card≤ h:=
  (Finset.card_union_le _ _).trans (by have:=V.aP; omega)
 obtain ⟨T,ai,hcl,aW,nb⟩:=P.k6 hx ht.ge ha
 have ht':Disjoint (U∪D) T:=by
  refine Finset.disjoint_right.mpr fun y hy hu=>?_
  exact (aW y hy).elim (fun h=> Finset.disjoint_left.mp a6 hu h) fun h=> h.1 hu
 obtain ⟨hu,hd'⟩:=Finset.disjoint_union_left.mp ht'
 have hdu:=Finset.disjoint_union_left.mpr ⟨V.bX,hd'.symm⟩
 refine ⟨U∪T,k+1,V.tiles.join (gy hcl) hu,hdu,?_,
  P.i7 F L he hdu ?_,?_,?_⟩
 ·rw [Finset.card_union_of_disjoint hu,hcl.card_eq]
  have:=V.aP
  omega
 ·intro i
  have hv:=V.equation i
  rw [gl,gl] at hv
  rw [gk c hu,nb,add_mul,one_mul]
  omega
 ·intro y hy
  obtain ⟨hm,hn⟩:=Finset.mem_sdiff.mp hy
  intro hy'
  apply V.clear y hm (fun hy=> hn (Finset.mem_union_left _ (Finset.mem_union_left _ hy)))
   (fun hy=> hn (Finset.mem_union_right _ hy)) _ hy'
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rintro (rfl|rfl|rfl)
  ·exact hn (Finset.mem_union_left _ (Finset.mem_union_right _ (ai (by simp))))
  ·exact hr.good_left hy'
  exact hr.good_right hy'
 ·intro _
  have heq:T∩ab c none={u,x}:=by
   symm
   apply Finset.eq_of_subset_of_card_le (Finset.subset_inter ai hx.sub)
   rw [← cH,nb,ak,ht,hx.size]
  have eq:ab c none \ (U∪T∪D)=((ab c none \ (U∪D)).erase u).erase x:=by
   ext y
   have hy:=Finset.ext_iff.mp heq y
   simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton] at hy
   simp only [Finset.mem_erase,Finset.mem_union,Finset.mem_sdiff]
   tauto
  rwa [eq]
end Kb
namespace Kb
open Ks.b3
variable {W I:Type} [Fintype W] [Fintype I] {G:SimpleGraph W}
 [DecidableRel G.Adj] {x y:W} {U A B S T:Finset W} {c:W→ Option I}
 {d n r m p t a h z N k:ℕ}
 {j i:Option I} {f:Option I→ℕ} {J:Type} [Fintype J]
variable {src dst:J→ Option I} {E:J→ Finset W} {K:Finset J} {D R Z:Finset W}
variable (P:ah G c d t m p a h z) (F:cl c d t m p N f)
 (L:dg c d t m a N f src dst)
 (b:b2 G c t a src E) (V:dO G c d t a h src dst E K D R U k)
include P F L b in
lemma ah.vZ
  (hc:t=2→(∀i,(ab c (some i)).card≤ m)∧¬∃u v w,dL G c a h u v w)
  (hd:Disjoint D (Finset.univ.biUnion E∪∅)) (he:aj c D=f):
  ∃ U k,db G c d t a h N D U k:=by
 obtain ⟨U,k,V⟩:=P.ky F L b (by simp) (by simp) hd he (K:=Finset.univ) (by simp)
 have hh:D.card+U.card≤ h:=by have:=V.aP; omega
 have hg (x) (hx:x∈ ab c none \ (U∪D)):x∉aJ G c a:=by
  obtain ⟨hm,hn⟩:=Finset.mem_sdiff.mp hx
  exact V.clear _ hm (fun h=> hn (Finset.mem_union_left _ h))
   (fun h=> hn (Finset.mem_union_right _ h)) (by simp)
 refine ⟨U,k,V.tiles,V.bX,hh,P.jd F L V he,hg,fun ht=>?_⟩
 refine P.vY ht (hc ht).1 (hc ht).2 Finset.sdiff_subset ?_ hg ?_
 ·apply le_trans (Finset.card_le_card (t:=U∪D) ?_)
  ·exact (Finset.card_union_le _ _).trans (by omega)
  intro x hx
  obtain ⟨hm,hn⟩:=Finset.mem_sdiff.mp hx
  exact Classical.byContradiction fun h=> hn (Finset.mem_sdiff.mpr ⟨hm,h⟩)
 have hq:=P.jd F L V he none
 rw [ak,ht] at hq
 exact ⟨N-k,by omega⟩
include P F in
lemma ah.oR:
  ∃ Z:Finset W,Z.card+∑ i,f i≤ h∧
   ∀ D:Finset W,Disjoint D Z→ aj c D=f→
    ∃ U k,db G c d t a h N D U k:=by
 obtain ⟨J,inst,src,dst,L⟩:=P.x0 F
 obtain ⟨E,b⟩:=P.o8 L
 by_cases h₁:t=2∧∃ i,m<(ab c (some i)).card
 ·obtain ⟨ht,i,hi⟩:=h₁
  obtain ⟨u,hu,hv⟩:=L.parity ht i hi
  exact ⟨_,P.i2 F L b (R:=∅) (by simp),
   fun _=> P.qz F L b ht (u:=u) (by simp [hu]) hv⟩
 by_cases h₂:t=2∧∃ u v w,dL G c a h u v w
 ·obtain ⟨ht,_,_,_,hr⟩:=h₂
  exact ⟨_,P.i2 F L b hr.bi.2,fun _=> P.xp F L b ht hr⟩
 have hc (ht:t=2):(∀i,(ab c (some i)).card≤ m)∧
   ¬∃u v w,dL G c a h u v w:=
  ⟨fun i=> le_of_not_gt fun h=> h₁ ⟨ht,i,h⟩,fun h=> h₂ ⟨ht,h⟩⟩
 exact ⟨_,P.i2 F L b (R:=∅) (by simp),fun _=> P.vZ F L b hc⟩
include P F in
lemma ah.iI (V:db G c d t a h N D U k):
  k≤ N∧m≤ N-k+h∧
   ∀ i,(ab c i \ (U∪D)).card=(N-k)*ak t i:=by
 have hs:=V.tiles.size
 have hh:=V.aP
 have hn:=P.lA F
 have:=P.ck
 have hk:=Nat.mul_le_mul_left k (show 2≤ d+1 by have:=P.aO.degree; omega)
 refine ⟨by omega,by omega,fun i=>?_⟩
 rw [Nat.sub_mul]
 have:=V.count i
 omega
end Kb
namespace Kb
variable {W I:Type} [Fintype W] [Fintype I] {G:SimpleGraph W}
 [DecidableRel G.Adj] {x y:W} {U A B S T:Finset W} {c:W→ Option I}
 {d n r m p t a h z N k:ℕ}
 {j i:Option I} {f:Option I→ℕ} {J:Type} [Fintype J]
variable {src dst:J→ Option I} {E:J→ Finset W} {K:Finset J} {D R Z:Finset W}
variable {ℓ:ℕ} {C:J→ Finset W} {Q:Finset (Finset W)}
omit [Fintype W] [DecidableRel G.Adj] in
lemma gT (hc:Fintype.card J=N)
  (h:∀ j,C j⊆U∧G.IsNClique (r+1) (C j))
  (hd:∀ i j,i≠j→ Disjoint (C i) (C j)):
  bF G U (r+1) N:=by
 have hi:Function.Injective C:=by
  intro i j e
  by_contra hne
  have hh:=hd i j hne
  rw [e] at hh
  have h₀:=disjoint_self.mp hh
  have:=(h j).2.card_eq
  simp [h₀] at this
 refine ⟨Finset.univ.image C,by rw [Finset.card_image_of_injective _ hi,Finset.card_univ,hc],?_,?_⟩
 ·intro T hT
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hT
  exact h _
 intro A hA B hB hn
 obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hA
 obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hB
 exact hd i j (fun e=> hn (congrArg C e))
omit [Fintype W] [DecidableRel G.Adj] in
lemma xA (G:SimpleGraph W) (hn:U.card=N):
  bF G U 1 N:=by
 refine gT (C:=fun i:↥U=>{i.val}) ((Fintype.card_coe U).trans hn)
  (fun i=>⟨Finset.singleton_subset_iff.mpr i.property,?_⟩) ?_
 ·simp [SimpleGraph.isNClique_iff]
 intro i j hn
 simp [show i.val≠j.val from fun h=> hn (Subtype.ext h)]
omit [Fintype W] in
lemma ql (ha:A.card=Fintype.card J) (hb:(r+1)*h≤ A.card)
  (h₁:∀ x∈ U,ae G x A≤ h) (h₂:∀ y∈ A,ae G y U≤ h)
  (hc:∀ j,C j⊆U∧(C j).card=r)
  (hd:∀ i j,i≠j→ Disjoint (C i) (C j)) (K:Finset J):
  K.card≤(K.biUnion fun j=> aM G (C j) A).card:=by
 rcases K.eq_empty_or_nonempty with rfl|⟨i,hi⟩
 ·simp
 by_cases hs:A⊆K.biUnion fun j=> aM G (C j) A
 ·exact (Finset.card_le_univ K).trans (ha.ge.trans (Finset.card_le_card hs))
 obtain ⟨y,hy,hn⟩:=Finset.not_subset.mp hs
 have hh (j) (hj:j∈ K):∃ x∈ C j,¬ G.Adj y x:=by
  by_contra! hf
  exact hn (Finset.mem_biUnion.mpr ⟨j,hj,aT.mpr ⟨hy,hf⟩⟩)
 choose f hf he using fun j:↥K=> hh j.val j.property
 have hin:Function.Injective f:=by
  intro j k h
  by_contra ne
  exact Finset.disjoint_left.mp (hd j k (fun e=> ne (Subtype.ext e))) (hf j) (h.symm ▸ hf k)
 have hk:K.card≤ h:=by
  have ai:Finset.univ.image f⊆U.filter (fun x=>¬ G.Adj y x):=by
   intro x hx
   obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hx
   exact Finset.mem_filter.mpr ⟨(hc j).1 (hf j),he j⟩
  have:=(Finset.card_le_card ai).trans (h₂ y hy)
  rwa [Finset.card_image_of_injective _ hin,Finset.card_univ,Fintype.card_coe] at this
 have hl:=cz G (U:=C i) (S:=A) fun x hx=> h₁ x ((hc i).1 hx)
 rw [(hc i).2] at hl
 rw [add_mul,one_mul] at hb
 exact le_trans (show K.card≤(aM G (C i) A).card by omega)
  (Finset.card_le_card (Finset.subset_biUnion_of_mem (fun j=> aM G (C j) A) hi))
end Kb
namespace Kb
variable {W I:Type} [Fintype W] [Fintype I] {G:SimpleGraph W}
 [DecidableRel G.Adj] {x y:W} {U A B S T:Finset W} {c:W→ Option I}
 {d n r m p t a h z N k:ℕ}
 {j i:Option I} {f:Option I→ℕ} {J:Type} [Fintype J]
variable {src dst:J→ Option I} {E:J→ Finset W} {K:Finset J} {D R Z:Finset W}
variable {ℓ:ℕ} {C:J→ Finset W} {Q:Finset (Finset W)}
variable (P:ah G c d t m p a h z) (F:cl c d t m p N f)
 (V:db G c d t a h N D U k)
omit [Fintype W] in
lemma bF.extend (b:bF G U r N) (ha:A.card=N)
  (hb:(r+1)*h≤ A.card) (hu:Disjoint U A)
  (h₁:∀ x∈ U,ae G x A≤ h) (h₂:∀ y∈ A,ae G y U≤ h):
  bF G (U∪A) (r+1) N:=by
 obtain ⟨Q,hq,hQ,hd⟩:=b
 have bv:=(Fintype.card_coe Q).trans hq
 let L (j:↥Q):=aM G j.val A
 have ai (j:↥Q):=(hQ _ j.property).1
 have hcl (j:↥Q):=(hQ _ j.property).2
 have he (i j:↥Q) (h:i≠j):Disjoint i.val j.val:=
  hd i.property j.property (fun e=> h (Subtype.ext e))
 obtain ⟨f,hf,hg⟩:=(Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp
  (ql (C:=fun (j:↥Q)=> j.val) (ha.trans bv.symm) hb h₁ h₂
   (fun j=>⟨ai j,(hcl j).card_eq⟩) he)
 have hA (j):=(aT.mp (hg j)).1
 have hn (i j:↥Q):f i∉j.val:=fun h=> Finset.disjoint_left.mp hu (ai j h) (hA i)
 refine gT (C:=fun j:↥Q=> insert (f j) j.val) bv (fun j=>?_) (fun i j ne=>?_)
 ·refine ⟨Finset.insert_subset (Finset.mem_union_right _ (hA j))
   ((ai j).trans Finset.subset_union_left),G.isNClique_iff.mpr ⟨?_,?_⟩⟩
  ·rw [Finset.coe_insert]
   exact (G.isNClique_iff.mp (hcl j)).1.insert fun x hx _=>(aT.mp (hg j)).2 x hx
  rw [Finset.card_insert_of_notMem (hn j j),(hcl j).card_eq]
 refine Finset.disjoint_left.mpr fun x hx hy=>?_
 rcases Finset.mem_insert.mp hx with rfl|hx
 ·exact (Finset.mem_insert.mp hy).elim (fun e=> ne (hf e)) (hn i j)
 rcases Finset.mem_insert.mp hy with rfl|hy
 ·exact hn j i hx
 exact Finset.disjoint_left.mp (he i j ne) hx hy
def dm {I W:Type} [Fintype W] (c:W→ Option I) (S:Finset W) (L:Finset I):=
 (ab c none \ S)∪L.biUnion fun i=> ab c (some i) \ S
omit [Fintype I] in
lemma kr {L:Finset I}:x∈ dm c S L↔
  x∉S∧(c x=none∨∃ i∈ L,c x=some i):=by
 simp only [dm,Finset.mem_union,Finset.mem_sdiff,Finset.mem_biUnion,ar]
 grind
omit [Fintype I] in
lemma xc (c:W→ Option I) (S:Finset W) (L:Finset I) (i):
  dm c S (insert i L)=dm c S L∪(ab c (some i) \ S):=by
 rw [dm,dm,Finset.biUnion_insert,Finset.union_comm (ab c (some i) \ S),
  Finset.union_assoc]
lemma xb (c:W→ Option I) (S:Finset W):
  dm c S Finset.univ=Finset.univ \ S:=by
 ext x
 cases h:c x<;> simp [kr,h]
include P F V
lemma ah.oG (hf:bF G (ab c none \ (U∪D)) t (N-k)) (L:Finset I):
  bF G (dm c (U∪D) L) (t+L.card) (N-k):=by
 obtain ⟨_,na,counts⟩:=P.iI F V
 induction L using Finset.induction_on with
 | empty=> simpa [dm] using hf
 | @insert i L hi ih=>
  have ka (x) (hx:x∈ dm c (U∪D) L):c x≠some i:=by
   intro he
   rcases (kr.mp hx).2 with e|⟨j,hj,e⟩
   ·simp [he] at e
   exact hi ((Option.some.inj (e.symm.trans he)) ▸ hj)
  have bv:(ab c (some i) \ (U∪D)).card=N-k:=by
   simpa only [ak,mul_one] using counts (some i)
  rw [xc,Finset.card_insert_of_notMem hi,← add_assoc]
  apply ih.extend (h:=5*h) bv
  ·rw [bv]
   have hs:=P.aO.below
   rw [mul_assoc] at hs
   have hh:=Nat.le_mul_of_pos_left h (show 0< d+1 by omega)
   have hl:=Finset.card_le_univ (insert i L)
   rw [Finset.card_insert_of_notMem hi] at hl
   have:=P.total
   rw [← mul_assoc,mul_comm _ 5,mul_assoc]
   have:=Nat.mul_le_mul_right h (show t+L.card+1≤ d+1 by omega)
   omega
  ·exact Finset.disjoint_left.mpr fun x hx hx'=>
    ka x hx (ar.mp (Finset.mem_sdiff.mp hx').1)
  ·intro x hx
   apply (cL G x Finset.sdiff_subset).trans
   apply P.nY (ka x hx)
   by_cases h:c x=none
   ·exact Or.inr (V.clean x (Finset.mem_sdiff.mpr ⟨ar.mpr h,(kr.mp hx).1⟩))
   exact Or.inl h
  ·exact fun x hx=> P.cross x i (ar.mp (Finset.mem_sdiff.mp hx).1) _ ka
lemma ah.oc (hf:bF G (ab c none \ (U∪D)) t (N-k)):
  bF G (Finset.univ \ D) (d+1) N:=by
 have m0:=P.oG F V hf Finset.univ
 rw [xb,Finset.card_univ,add_comm t,P.total] at m0
 have hk:=(P.iI F V).1
 have ht:bm G (d+1) (N-k) (Finset.univ \ (U∪D)):=by
  refine ⟨?_,m0⟩
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
   Finset.card_union_of_disjoint V.bX,Finset.card_univ,V.tiles.size,Nat.sub_mul]
  have hh:D.card=∑ i,f i:=by
   have h₁:=(Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (U∪D)))
   rw [Finset.card_union_of_disjoint V.bX,Finset.card_univ,V.tiles.size] at h₁
   have he:=F.order
   have hc:=Finset.sum_congr (s₁:=Finset.univ) rfl fun i _=> V.count i
   rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,kB,P.total] at hc
   have hw:∑ i,(ab c i \ (U∪D)).card=(Finset.univ \ (U∪D)).card:=by
    rw [← eQ c]
    apply Finset.sum_congr rfl
    intro i _
    rw [cH]
    congr 1
    ext
    simp only [Finset.mem_sdiff,Finset.mem_univ,Finset.mem_inter]
    tauto
   rw [hw] at hc
   rw [mul_comm (d+1) N] at he
   omega
  rw [hh,← F.order,mul_comm (d+1) N]
  omega
 have a6:Disjoint U (Finset.univ \ (U∪D)):=Finset.disjoint_left.mpr fun _ hx h=>
  (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hx)
 have heq:U∪(Finset.univ \ (U∪D))=Finset.univ \ D:=by
  ext x
  simp only [Finset.mem_sdiff,Finset.mem_univ,Finset.mem_union]
  have:x∈ U→ x∈ D→ False:=fun hx=> Finset.disjoint_left.mp V.bX hx
  tauto
 have he:=(V.tiles.join ht a6).ff
 rwa [heq,Nat.add_sub_of_le hk] at he
end Kb
namespace Kb
def gH (t Z C:ℕ):Prop:=
 ∀ (W:Type) [Fintype W] (G:SimpleGraph W) [DecidableRel G.Adj]
  (B:Finset W) (N h z:ℕ),1≤ h→ C*h≤ N→ N≤ Z*z→
  B.card=t*N→(∀x∈ B,ae G x B≤ N+h)→
  bq G (N+h) z B→ bF G B t N
def gG:Prop:=∀ t Z:ℕ,3≤ t→1≤ Z→∃ C,gH t Z C
variable {W I:Type} [Fintype W] [Fintype I] {G:SimpleGraph W}
 [DecidableRel G.Adj] {x y:W} {U A B S T:Finset W} {c:W→ Option I}
 {d n r m p t a h z N k:ℕ}
 {j i:Option I} {f:Option I→ℕ} {J:Type} [Fintype J]
variable {src dst:J→ Option I} {E:J→ Finset W} {K:Finset J} {D R Z:Finset W}
variable {ℓ:ℕ} {C:J→ Finset W} {Q:Finset (Finset W)}
variable (P:ah G c d t m p a h z) (F:cl c d t m p N f)
 (V:db G c d t a h N D U k)
variable {Z' C':ℕ}
lemma u4 (hf:gG) (d:ℕ) (hZ:1≤ Z'):
  ∃ C,∀ t,3≤ t→ t≤ d+1→ gH t Z' C:=by
 have h (t:ℕ):∃ C,3≤ t→ gH t Z' C:=by
  by_cases ht:3≤ t
  ·obtain ⟨C,hc⟩:=hf t Z' ht hZ
   exact ⟨C,fun _=> hc⟩
  exact ⟨0,fun h=>(ht h).elim⟩
 choose C hC using h
 let D:=Finset.range (d+2)
 refine ⟨∑t∈ D,C t,fun t ht hu W _ G _ B N h z hh hm=>?_⟩
 exact hC t ht W G B N h z hh ((Nat.mul_le_mul_right h
  (Finset.single_le_sum (f:=C) (fun _ _=> Nat.zero_le _)
   (show t∈ D from Finset.mem_range.mpr (by omega)))).trans hm)
include P F V
lemma ah.qx (ht:t≤2):bF G (Finset.univ \ D) (d+1) N:=by
 have hq:=(P.iI F V).2.2 none
 apply P.oc F V
 rw [ak,mul_comm] at hq
 rcases (show t=1∨t=2 by have:=P.last; omega) with rfl|rfl
 ·rw [one_mul] at hq
  exact xA G hq
 exact wl (V.paired rfl) hq
lemma ah.qw (ht:3≤ t) (hf:gH t Z' C')
  (hn:Fintype.card W≤ Z'*z)
  (hi:(d+1)*(C'+2)*h≤ Fintype.card W):
  bF G (Finset.univ \ D) (d+1) N:=by
 obtain ⟨hk,hm,hc⟩:=P.iI F V
 apply P.oc F V
 have hN:N-k≤ Fintype.card W:=by
  have:=Nat.le_mul_of_pos_left N (show 0< d+1 by omega)
  have:=F.order
  omega
 have gf:C'*h≤ N-k:=by
  have ho:=P.aO.order.2
  rw [mul_assoc] at hi
  have hh:=(Nat.mul_lt_mul_left (show 0< d+1 by omega)).mp
   (hi.trans_lt (lt_trans (Nat.lt_succ_self _) ho))
  rw [add_mul] at hh
  omega
 refine hf W G _ _ h z P.ck.1 gf (hN.trans hn) ?_ (fun x _=>
  (P.b1 x _).trans hm) ?_
 ·rw [hc,ak,mul_comm]
 exact (P.strong (by omega)).inherit Finset.sdiff_subset le_rfl (by omega)
omit P F V in
lemma pU (hf:gG) (d:ℕ):iU d:=by
 intro Z hZ
 obtain ⟨C,hC⟩:=u4 hf d hZ
 refine ⟨(d+1)*(C+2),?_⟩
 intro W _ I _ G _ c t m p a h z P hn hi N f F
 obtain ⟨R,hR,hr⟩:=P.oR F
 refine ⟨R,hR,fun D hd he=>?_⟩
 obtain ⟨U,k,V⟩:=hr D hd (funext he)
 by_cases ht:t≤2
 ·exact P.qx F V ht
 have hl:3≤ t:=by omega
 exact P.qw F V hl (hC t hl (by have:=P.total; omega)) hn hi
omit P F V in
lemma qq (hf:gG) (hd:2≤ d):Few d:=
 qp hd (pU hf d)
end Kb
namespace Kb
variable {W:Type} {G:SimpleGraph W} [DecidableRel G.Adj]
 {U S T A B:Finset W} {m z r t k e R n N h:ℕ}
 {w:W→ℝ} {L M H D C a b:ℝ}
lemma vv (f:W→ℝ) (hf:∀ x∈ S,0≤ f x)
  (hd:∑ x∈ S,f x≤ D) (hm:0< m) (hr:(m:ℝ)≤ C*z):
  (S.filter fun x=> C*D< m*f x).card< z:=by
 have hz:0< z:=by
  by_contra! hn
  simp [Nat.eq_zero_of_le_zero hn] at hr
  omega
 let E:=S.filter fun x=> C*D< m*f x
 have hs:E⊆S:=Finset.filter_subset _ _
 by_contra! he
 have hk:z≤ E.card:=he
 have hp:0≤ C:=by
  by_contra! h
  have:=mul_neg_of_neg_of_pos h (show 0<(z:ℝ) by positivity)
  linarith
 have hD:=(Finset.sum_nonneg hf).trans hd
 have ai:∑ x∈ E,f x≤ D:=(Finset.sum_le_sum_of_subset_of_nonneg hs
  (fun x hx _=> hf x hx)).trans hd
 have hh:∑ _∈ E,C*D<∑ x∈ E,m*f x:=
  Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (hz.trans_le hk)) fun x hx=>
   (Finset.mem_filter.mp hx).2
 rw [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at hh
 have le:(m:ℝ)≤ C*E.card:=hr.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hp)
 linarith only [hh,mul_le_mul_of_nonneg_right le hD,
  mul_le_mul_of_nonneg_left ai (show (0:ℝ)≤ m by positivity)]
lemma kR (hl:∑ x∈ S,max (a-w x) 0≤ D)
  (hm:0< m) (hr:(m:ℝ)≤ C*z):
  ∃ T⊆S,S.card< T.card+z∧∀ x∈ T,m*a≤ m*w x+C*D:=by
 let E:=S.filter fun x=> C*D< m*max (a-w x) 0
 have he:E.card< z:=vv (fun x=> max (a-w x) 0)
  (fun _ _=> le_max_right _ _) hl hm hr
 have hh:=Finset.card_sdiff_add_card_eq_card (show E⊆S from Finset.filter_subset _ _)
 refine ⟨S \ E,Finset.sdiff_subset,by omega,fun x hx=>?_⟩
 obtain ⟨hx,hn⟩:=Finset.mem_sdiff.mp hx
 have hh:(m:ℝ)*max (a-w x) 0≤ C*D:=le_of_not_gt fun h=>
  hn (Finset.mem_filter.mpr ⟨hx,h⟩)
 linarith [mul_le_mul_of_nonneg_left (le_max_left (a-w x) 0) (Nat.cast_nonneg (α:=ℝ) m)]
lemma wt (hu:U⊆S) (hcl:G.IsNClique k U)
  (hd:∀ x∈ S,ae G x T≤ m) (ht:T⊆S)
  (bn:∀ i< k+r,i*m< T.card):
  ∃ L:Finset W,L⊆T∧Disjoint U L∧L.card=r∧G.IsNClique (k+r) (U∪L):=by
 induction r with
 | zero=> exact ⟨∅,Finset.empty_subset _,by simp,rfl,by simpa⟩
 | succ r ih=>
  obtain ⟨L,hs,he,hc,hh⟩:=ih fun i hi=> bn i (by omega)
  have h:=cz G (U:=U∪L)
   fun x hx=> hd x (Finset.union_subset hu (hs.trans ht) hx)
  rw [hh.card_eq] at h
  have:=bn (k+r) (by omega)
  obtain ⟨x,hx⟩:=Finset.card_pos.mp (show 0<(aM G (U∪L) T).card by omega)
  obtain ⟨hx,ha⟩:=aT.mp hx
  have hn:x∉U∪L:=fun hm=>(ha x hm).ne rfl
  have hx':x∉L:=fun h=> hn (Finset.mem_union_right _ h)
  refine ⟨insert x L,Finset.insert_subset hx hs,?_,by rw [Finset.card_insert_of_notMem hx',hc],?_⟩
  ·exact Finset.disjoint_right.mpr fun y hy h=>(Finset.mem_insert.mp hy).elim
    (fun e=> hn (Finset.mem_union_left _ (e ▸ h))) fun h'=> Finset.disjoint_left.mp he h h'
  rw [Finset.union_insert,← add_assoc]
  refine G.isNClique_iff.mpr ⟨?_,by rw [Finset.card_insert_of_notMem hn,hh.card_eq]⟩
  rw [Finset.coe_insert]
  exact (G.isNClique_iff.mp hh).1.insert fun y hy _=> ha y hy
end Kb
namespace Kb
def dN {W:Type} (G:SimpleGraph W) (S:Finset W) (t:ℕ) (w:W→ℝ) (M:ℝ):=
 ∀ T⊆S,G.IsNClique t T→∑ x∈ T,w x≤ M
variable {W:Type} {G:SimpleGraph W} [DecidableRel G.Adj]
 {U S T A B:Finset W} {m z r t k e R n N h:ℕ}
 {w:W→ℝ} {L M H D C a b:ℝ}
lemma x9 (hm:0< m) (hz:m≤ R*z) (ha:A.card=m)
  (hr:bq G m z A) (hl:∑ x∈ A,max (a-w x) 0≤ D):
  ∃ U⊆A,G.IsNClique 2 U∧2*(m*a - (R:ℝ)*D)≤(m:ℝ)*∑x∈ U,w x:=by
 obtain ⟨T,ht,hc,he⟩:=kR hl hm (C:=R) (z:=z) (by exact_mod_cast hz)
 obtain ⟨x,hx,y,hy,had⟩:=hr.ce ht (by omega)
 refine ⟨{x,y},Finset.insert_subset (ht hx) (Finset.singleton_subset_iff.mpr (ht hy)),
  G.isNClique_iff.mpr ⟨?_,Finset.card_pair had.ne⟩,?_⟩
 ·rw [Finset.coe_insert,Finset.coe_singleton]
  exact SimpleGraph.isClique_pair.mpr fun _=> had
 rw [Finset.sum_pair had.ne]
 linarith only [he x hx,he y hy]
lemma x8 (hm:0< m) (hn:S.card+e=(k+2)*m) (he:2*e≤ m)
  (hd:∀ x∈ S,ae G x S≤ m) (cr:dN G S (k+2) w M)
  (hu:U⊆S) (hc:G.IsNClique 2 U) (hl:∑ x∈ S,max (b-w x) 0≤ L):
  (m:ℝ)*(∑x∈ U,w x)+(k:ℝ)*(m*b - 2*L)≤ m*M:=by
 obtain ⟨T,ht,hc',hh⟩:=kR hl hm (C:=2) (z:=m-e)
  (by exact_mod_cast (show m≤2*(m-e) by omega))
 have bn (i:ℕ) (hi:i<2+k):i*m< T.card:=by
  have h₁:=Nat.mul_le_mul_right m (show i≤ k+1 by omega)
  rw [add_mul,one_mul] at h₁
  rw [add_mul] at hn
  omega
 obtain ⟨A,ha,a6,hA,nl⟩:=wt hu hc
  (fun x hx=>(cL G x ht).trans (hd x hx)) ht bn
 rw [add_comm 2] at nl
 have h₁:=cr _ (Finset.union_subset hu (ha.trans ht)) nl
 rw [Finset.sum_union a6] at h₁
 have h₂:∑ _∈ A,((m:ℝ)*b - 2*L)≤∑ x∈ A,m*w x:=
  Finset.sum_le_sum fun x hx=> sub_le_iff_le_add.mpr (hh x (ha hx))
 rw [Finset.sum_const,nsmul_eq_mul,hA,← Finset.mul_sum] at h₂
 linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) m),h₂]
def ch (R:ℕ):ℕ→ℝ
 | 0=>1
 | k+1=>
  let C:=ch R k
  1+C+(k+1:ℝ)*(1+2*R+2*k*(1+C))
lemma iv (R k:ℕ):0< ch R k:=by
 induction k with
 | zero=> simp [ch]
 | succ k ih=> rw [ch]; positivity
end Kb
namespace Kb
variable {W:Type} {G:SimpleGraph W} [DecidableRel G.Adj]
 {U S T A B:Finset W} {m z r t k e R n N h:ℕ}
 {w:W→ℝ} {L M H D C a b:ℝ}
lemma vk (k R m:ℕ)
  (hu:(m:ℝ)*M≤ m*a+(k+1:ℝ)*m*b+D)
  (hl:2*((m:ℝ)*a-R*D)+(k:ℝ)*(m*b-2*((1+C)*D))≤ m*M):
  (m:ℝ)*(a-b)≤(1+2*R+2*k*(1+C))*D:=by
 linarith only [hu,hl]
lemma o3 (hm:0< m) (hz:m≤ R*z)
  (hn:S.card+e=(k+2)*m) (he:2*e≤ m) (hr:bq G m z S)
  (hd:∀ x∈ S,ae G x S≤ m) (cr:dN G S (k+2) w M)
  (hs:A∪B=S) (a6:Disjoint A B) (ha:A.card=m)
  (hw:∀ x∈ S,w x≤ a) (hb:0≤ b) (hb':b≤ a)
  (hc:∀ x∈ B,w x≤ b)
  (ih₁:0≤ m*(M-a) -∑x∈ B,w x)
  (ih₂:∑ x∈ B,max (b-w x) 0≤ ch R k*(m*(M-a) -∑x∈ B,w x)):
  0≤(m:ℝ)*M -∑x∈ S,w x∧
   ∑ x∈ S,max (a-w x) 0≤ ch R (k+1)*(m*M -∑x∈ S,w x):=by
 let D:=(m:ℝ)*M -∑x∈ S,w x
 let C:=ch R k
 have cp:0≤ C:=(iv _ _).le
 have hA:A⊆S:=hs ▸ Finset.subset_union_left
 have hB:B⊆S:=hs ▸ Finset.subset_union_right
 have jT (f:W→ℝ):∑ x∈ S,f x=∑ x∈ A,f x+∑ x∈ B,f x:=by
  rw [← hs,Finset.sum_union a6]
 have hJ:∑ x∈ A,max (a-w x) 0=m*a -∑x∈ A,w x:=by
  rw [Finset.sum_congr rfl (fun x hx=> max_eq_left (sub_nonneg.mpr (hw x (hA hx)))),
   Finset.sum_sub_distrib,Finset.sum_const,ha,nsmul_eq_mul]
 have h₀:0≤ m*a -∑x∈ A,w x:=by
  rw [← hJ]
  exact Finset.sum_nonneg fun _ _=> le_max_right _ _
 have hD:D=(m*a -∑x∈ A,w x)+(m*(M-a) -∑x∈ B,w x):=by
  unfold D
  rw [jT]
  ring
 have dp:0≤ D:=by rw [hD]; exact add_nonneg h₀ ih₁
 have ha':∑ x∈ A,max (a-w x) 0≤ D:=by rw [hJ]; linarith only [hD,ih₁]
 have hbB:∑ x∈ B,max (b-w x) 0≤ C*D:=ih₂.trans
  (mul_le_mul_of_nonneg_left (by linarith only [hD,h₀]) cp)
 have ht:∑ x∈ S,max (b-w x) 0≤(1+C)*D:=by
  rw [jT,add_mul,one_mul]
  exact add_le_add ((Finset.sum_le_sum fun x _=>
   max_le_max (sub_le_sub hb' (le_refl (w x))) le_rfl).trans ha') hbB
 obtain ⟨U,hu,hcl,hwt⟩:=x9 hm hz ha
  (hr.inherit hA le_rfl le_rfl) ha'
 have hl:=x8 hm hn he hd cr (hu.trans hA) hcl ht
 have hsz:(B.card:ℝ)≤(k+1:ℝ)*m:=by
  have he:=Finset.card_union_of_disjoint a6
  rw [hs,ha] at he
  rw [add_mul] at hn
  exact_mod_cast (show B.card≤(k+1)*m by rw [add_mul,one_mul]; omega)
 have bY:∑ x∈ B,w x≤(k+1:ℝ)*m*b:=by
  have h:=Finset.sum_le_sum hc
  rw [Finset.sum_const,nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right hsz hb)
 have hup:(m:ℝ)*M≤ m*a+(k+1:ℝ)*m*b+D:=by
  linarith only [bY,hD,h₀]
 have gap:=vk (a:=a) (b:=b) (C:=C) k R m hup
  ((add_le_add_left hwt _).trans hl)
 refine ⟨dp,?_⟩
 have c4:∑ x∈ B,max (a-w x) 0≤ C*D+(k+1:ℝ)*((1+2*R+2*k*(1+C))*D):=by
  calc
   _≤∑ x∈ B,(max (b-w x) 0+(a-b)):=Finset.sum_le_sum fun x _=>
    max_le (by linarith only [le_max_left (b-w x) 0])
     (add_nonneg (le_max_right _ _) (sub_nonneg.mpr hb'))
   _≤_:=by
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    apply add_le_add hbB
    exact (mul_le_mul_of_nonneg_right hsz (sub_nonneg.mpr hb')).trans
     (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left gap (by positivity))
 rw [jT]
 apply (add_le_add ha' c4).trans
 rw [ch]
 change _≤(1+C+(k+1:ℝ)*(1+2*R+2*k*(1+C)))*D
 exact le_of_eq (by ring)
end Kb
namespace Kb
variable {W:Type} {G:SimpleGraph W} [DecidableRel G.Adj]
 {U S T A B:Finset W} {m z r t k e R n N h:ℕ}
 {w:W→ℝ} {L M H D C a b:ℝ}
omit [DecidableRel G.Adj] in
lemma dN.oT {x:W} (h:dN G S (k+1) w M)
  (hx:x∈ S) (hs:T⊆S) (ha:∀ y∈ T,G.Adj x y):
  dN G T k w (M-w x):=by
 intro A hA hc
 have hh:x∉A:=fun he=>(ha _ (hA he)).ne rfl
 have he:G.IsNClique (k+1) (insert x A):=by
  refine G.isNClique_iff.mpr ⟨?_,by rw [Finset.card_insert_of_notMem hh,hc.card_eq]⟩
  rw [Finset.coe_insert]
  exact (G.isNClique_iff.mp hc).1.insert fun y hy _=> ha y (hA hy)
 have:=h _ (Finset.insert_subset hx (hA.trans hs)) he
 rw [Finset.sum_insert hh] at this
 linarith
lemma yd (hm:0< m) (hz:m≤ R*z)
  (hn:S.card+e=(k+1)*m) (he:2*e≤ m)
  (hd:∀ x∈ S,ae G x S≤ m) (hr:bq G m z S)
  (hw:∀ x∈ S,0≤ w x) (cr:dN G S (k+1) w M)
  {x} (hx:x∈ S) (bk:∀ y∈ S,w y≤ w x):
  0≤(m:ℝ)*M -∑y∈ S,w y∧
   ∑ y∈ S,max (w x - w y) 0≤ ch R k*(m*M -∑y∈ S,w y):=by
 induction k generalizing S M x with
 | zero=>
  have hh:w x≤ M:=by
   simpa using cr {x} (Finset.singleton_subset_iff.mpr hx)
    (by simp [SimpleGraph.isNClique_iff])
  have h₁:(S.card:ℝ)*w x≤ m*M:=
   mul_le_mul (by exact_mod_cast (show S.card≤ m by simpa using (le_trans
    (Nat.le_add_right S.card e) hn.le))) hh (hw _ hx) (Nat.cast_nonneg _)
  have h₂:∑ y∈ S,max (w x-w y) 0=(S.card:ℝ)*w x -∑y∈ S,w y:=by
   rw [Finset.sum_congr rfl (fun y hy=> max_eq_left (sub_nonneg.mpr (bk y hy))),
    Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  have hp:0≤∑ y∈ S,max (w x-w y) 0:=Finset.sum_nonneg fun _ _=> le_max_right _ _
  rw [h₂,ch,one_mul]
  constructor<;> linarith only [h₁,h₂,hp]
 | succ k ih=>
  have h₀:=bj G x S
  have h₁:=hd x hx
  have hm':=Nat.le_mul_of_pos_left m (Nat.succ_pos k)
  have heq:S.card=(k+1)*m - e+m:=by
   rw [show (k+1+1)*m=(k+1)*m+m by ring] at hn
   change m≤(k+1)*m at hm'
   omega
  obtain ⟨B,hb,hc⟩:=Finset.exists_subset_card_eq
   (show (k+1)*m-e≤ aq G x S by omega)
  have hs:B⊆S:=hb.trans (Finset.filter_subset _ _)
  have hp:0< B.card:=by
   change m≤(k+1)*m at hm'
   omega
  obtain ⟨y,hy,hy'⟩:=Finset.exists_max_image B w (Finset.card_pos.mp hp)
  have hsz:B.card+e=(k+1)*m:=by
   change m≤(k+1)*m at hm'
   omega
  obtain ⟨hi,hj⟩:=ih hsz (fun x hx=>(cL G x hs).trans (hd x (hs hx)))
   (hr.inherit hs le_rfl le_rfl) (fun x hx=> hw x (hs hx))
   (cr.oT hx hs (fun _ hu=>(Finset.mem_filter.mp (hb hu)).2)) hy hy'
  exact o3 hm hz hn he hr hd cr (Finset.sdiff_union_of_subset hs)
   Finset.sdiff_disjoint (by rw [Finset.card_sdiff_of_subset hs]; omega)
   bk (hw y (hs hy)) (bk y (hs hy)) hy' hi hj
end Kb
namespace Kb
variable {W J:Type} {G:SimpleGraph W} [DecidableRel G.Adj]
 {U S T A B:Finset W} {m z r t k e R n N h l K:ℕ}
 {w:W→ℝ} {L M H D C a b:ℝ}
variable {I:Finset J} {v:J→ W} {p:J→ℝ} {x y:W}
lemma fH (hs:S.Nonempty) (hl:0< l) (hk:S.card≤ K*l)
  (hp:∀ i∈ I,0≤ p i)
  (A:J→ Finset W) (ha:∀ i∈ I,A i⊆S) (hc:∀ i∈ I,l≤(A i).card):
  ∃ x∈ S,∃ T⊆I,(∀i∈ T,x∈ A i)∧
   ∑ i∈ I,p i≤(K:ℝ)*∑i∈ T,p i:=by
 let b (x:W):=∑ i∈ I,if x∈ A i then p i else 0
 obtain ⟨x,hx,hb⟩:=Finset.exists_max_image S b hs
 have bY:(l:ℝ)*(∑i∈ I,p i)≤∑ x∈ S,b x:=by
  unfold b
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi=>?_
  have he:(S.filter fun x=> x∈ A i)=A i:=by
   ext y
   exact Finset.mem_filter.trans ⟨And.right,fun hy=>⟨ha i hi hy,hy⟩⟩
  rw [← Finset.sum_filter,he,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc i hi) (hp i hi)
 refine ⟨x,hx,I.filter (fun i=> x∈ A i),Finset.filter_subset _ _,
  fun _ hi=>(Finset.mem_filter.mp hi).2,?_⟩
 have hn:0≤ b x:=Finset.sum_nonneg fun i hi=> by split; exact hp i hi; exact le_rfl
 have hh:=bY.trans (Finset.sum_le_sum hb)
 rw [Finset.sum_const,nsmul_eq_mul] at hh
 rw [Finset.sum_filter]
 apply le_of_mul_le_mul_left _ (show 0<(l:ℝ) by positivity)
 exact hh.trans ((mul_le_mul_of_nonneg_right (show (S.card:ℝ)≤ K*(l:ℝ) by exact_mod_cast hk) hn).trans
  (by change (K:ℝ)*l*b x≤ l*(K*b x); exact le_of_eq (by ring)))
lemma bq.xU (hr:bq G m (4*l) S)
  (hs:A⊆S) (hn:m≤ A.card+2*l):
  l≤(A.filter fun x=> l≤ aq G x A).card:=by
 let T:=A.filter fun x=> l≤ aq G x A
 by_contra! h
 change T.card< l at h
 have hh:=Finset.le_card_sdiff T A
 apply hr (A \ T) (Finset.sdiff_subset.trans hs)
 refine ⟨by omega,fun x hx=>?_⟩
 have hl:aq G x A< l:=lt_of_not_ge fun h=>(Finset.mem_sdiff.mp hx).2
  (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1,h⟩)
 exact (j2 G x Finset.sdiff_subset).trans (by omega)
lemma yc (hl:0< l) (hm:4*l≤ m)
  (hk:S.card≤ K*l) (hs:2*m≤ S.card+2*l)
  (hd:∀ x∈ S,ae G x S≤ m) (hr:bq G m (4*l) S)
  (hp:∀ i∈ I,0≤ p i) (hv:∀ i∈ I,ae G (v i) S≤ m):
  ∃ U⊆S,G.IsNClique 2 U∧∃ J'⊆I,(∀i∈ J',∀ x∈ U,G.Adj (v i) x)∧
   ∑ i∈ I,p i≤(K:ℝ)^2*∑i∈ J',p i:=by
 let A i:=S.filter (G.Adj (v i))
 let B i:=(A i).filter fun x=> l≤ aq G x (A i)
 have hc (i) (hi:i∈ I):l≤(B i).card:=by
  apply hr.xU (Finset.filter_subset _ _)
  have:=bj G (v i) S
  have:=hv i hi
  change m≤ aq G (v i) S+_
  omega
 obtain ⟨x,hx,L,hL,hx',hq⟩:=fH (Finset.card_pos.mp (by omega)) hl hk hp B
  (fun _ _=>(Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) hc
 let T:=S.filter (G.Adj x)
 have hT:T.Nonempty:=by
  apply Finset.card_pos.mp
  change 0< aq G x S
  have:=bj G x S
  have:=hd x hx
  omega
 obtain ⟨y,hy,J',hJ,hy',hq'⟩:=fH hT hl
  ((Finset.card_le_card (Finset.filter_subset _ _)).trans hk)
  (fun i hi=> hp i (hL hi)) (fun i=>(A i).filter (G.Adj x))
  (fun _ _=> Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  (fun i hi=>(Finset.mem_filter.mp (hx' i hi)).2)
 obtain ⟨hy,ha⟩:=Finset.mem_filter.mp hy
 refine ⟨{x,y},Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy),
  G.isNClique_iff.mpr ⟨?_,Finset.card_pair ha.ne⟩,J',hJ.trans hL,?_,?_⟩
 ·rw [Finset.coe_insert,Finset.coe_singleton]
  exact SimpleGraph.isClique_pair.mpr fun _=> ha
 ·intro i hi u hu
  rcases Finset.mem_insert.mp hu with rfl|h
  ·exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hx' i (hJ hi))).1).2
  rw [Finset.mem_singleton.mp h]
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hy' i hi)).1).2
 rw [sq,mul_assoc]
 exact hq.trans (mul_le_mul_of_nonneg_left hq' (by positivity))
end Kb
namespace Kb
structure aE (W:Type) where
 aV:W
 a8:Finset W
def aE.bd {W:Type} (b:aE W):Finset W:=insert b.aV b.a8
structure aE.dP {W:Type} (b:aE W) (G:SimpleGraph W)
  (t:ℕ) (S:Finset W):Prop where
 sub:b.bd⊆S
 ev:b.aV∉b.a8
 clique:G.IsNClique t b.bd
def aE.dr {W:Type} (b:aE W) (G:SimpleGraph W) (v:W) (T:Finset W):=
 (∀y∈ T,G.Adj b.aV y)∧(∀x∈ b.a8,G.Adj v x)
variable {W J:Type} {G:SimpleGraph W} [DecidableRel G.Adj]
 {U S T A B:Finset W} {m z r t k e R n N h l K:ℕ}
 {w:W→ℝ} {L M H D C a b:ℝ}
variable {I:Finset J} {v:J→ W} {p:J→ℝ} {x y:W}
lemma yb (hl:0< l) (hm:4*l≤ m)
  (hk:S.card≤ K*l) (hs:(k+2)*m≤ S.card+2*l)
  (hd:∀ x∈ S,ae G x S≤ m) (hr:bq G m (4*l) S)
  (hp:∀ i∈ I,0≤ p i) (hv:∀ i∈ I,ae G (v i) S≤ m):
  ∃ U⊆S,G.IsNClique (k+2) U∧∃ J'⊆I,(∀i∈ J',∀ x∈ U,G.Adj (v i) x)∧
   ∑ i∈ I,p i≤(K:ℝ)^(k+2)*∑i∈ J',p i:=by
 induction k generalizing S I with
 | zero=> exact yc hl hm hk hs hd hr hp hv
 | succ k ih=>
  rw [show (k+1+2)*m=(k+2)*m+m by ring] at hs
  have hkm:2*m≤(k+2)*m:=by rw [add_mul]; omega
  obtain ⟨x,hx,L,hL,hx',hq⟩:=fH (Finset.card_pos.mp (by omega)) hl hk hp
   (fun i=> S.filter (G.Adj (v i))) (fun _ _=> Finset.filter_subset _ _) (by
    intro i hi
    change l≤ aq G (v i) S
    have:=bj G (v i) S
    have:=hv i hi
    omega)
  let T:=S.filter (G.Adj x)
  have ht:T⊆S:=Finset.filter_subset _ _
  have hn:(k+2)*m≤ T.card+2*l:=by
   change _≤ aq G x S+_
   have:=bj G x S
   have:=hd x hx
   omega
  obtain ⟨U,hU,hcl,J',hJ,hu,hu'⟩:=ih ((Finset.card_le_card ht).trans hk) hn
   (fun y hy=>(cL G y ht).trans (hd y (ht hy))) (hr.inherit ht le_rfl le_rfl)
   (fun i hi=> hp i (hL hi))
   (fun i hi=>(cL G (v i) ht).trans (hv i (hL hi)))
  have ha (y) (hy:y∈ U):G.Adj x y:=(Finset.mem_filter.mp (hU hy)).2
  have hxu:x∉U:=fun h=>(ha x h).ne rfl
  refine ⟨insert x U,Finset.insert_subset hx (hU.trans ht),G.isNClique_iff.mpr ⟨?_,
   by rw [Finset.card_insert_of_notMem hxu,hcl.card_eq]⟩,J',hJ.trans hL,?_,?_⟩
  ·rw [Finset.coe_insert]
   exact (G.isNClique_iff.mp hcl).1.insert fun y hy _=> ha y hy
  ·intro i hi y hy
   rcases Finset.mem_insert.mp hy with rfl|h
   ·exact (Finset.mem_filter.mp (hx' i (hJ hi))).2
   exact hu i hi y h
  rw [show k+1+2=k+2+1 by omega,pow_succ',mul_assoc]
  exact hq.trans (mul_le_mul_of_nonneg_left hu' (by positivity))
lemma ye {targets:J→ Finset W}
  (ht:3≤ t) (hl:0< l) (hm:4*l≤ m) (hk:S.card≤ K*l)
  (hs:t*m≤ S.card+2*l) (hSB:S⊆B) (hd:∀ x∈ B,ae G x S≤ m) (hr:bq G m (4*l) S)
  (hp:∀ i∈ I,0≤ p i) (hc:∀ i∈ I,(targets i).card< t) (v:J→ W)
  (hv:∀ i∈ I,v i∈ B∧targets i⊆B):
  ∃ b:aE W,b.dP G t S∧∃ J'⊆I,(∀i∈ J',b.dr G (v i) (targets i))∧
   ∑ i∈ I,p i≤(K:ℝ)^t*∑ i∈ J',p i:=by
 obtain ⟨k,hk'⟩:∃ k,t=k+2+1:=⟨t-3,by omega⟩
 subst t
 rw [add_mul,one_mul] at hs
 obtain ⟨x,hx,L,hL,hx',hq⟩:=fH (Finset.card_pos.mp (by omega)) hl hk hp
  (fun i=> aM G (targets i) S) (fun _ _ _ h=>(aT.mp h).1) (by
   intro i hi
   have:=cz G (U:=targets i) (S:=S) fun x hx=> hd x ((hv i hi).2 hx)
   have:=Nat.mul_le_mul_right m (show (targets i).card≤ k+2 by have:=hc i hi; omega)
   omega)
 let T:=S.filter (G.Adj x)
 have ai:T⊆S:=Finset.filter_subset _ _
 have hn:(k+2)*m≤ T.card+2*l:=by
  change _≤ aq G x S+_
  have:=bj G x S
  have:=hd x (hSB hx)
  omega
 obtain ⟨U,hU,hcl,J',hJ,hu,hu'⟩:=yb (v:=v) hl hm
  ((Finset.card_le_card ai).trans hk) hn (fun y hy=>(cL G y ai).trans (hd y (hSB (ai hy))))
  (hr.inherit ai le_rfl le_rfl) (fun i hi=> hp i (hL hi))
  (fun i hi=>(cL G (v i) ai).trans (hd _ (hv _ (hL hi)).1))
 have ha (y) (hy:y∈ U):G.Adj x y:=(Finset.mem_filter.mp (hU hy)).2
 have hxu:x∉U:=fun h=>(ha x h).ne rfl
 refine ⟨⟨x,U⟩,⟨Finset.insert_subset hx (hU.trans ai),hxu,?_⟩,J',hJ.trans hL,
  fun i hi=>⟨(aT.mp (hx' i (hJ hi))).2,hu i hi⟩,?_⟩
 ·change G.IsNClique _ (insert x U)
  refine G.isNClique_iff.mpr ⟨?_,by rw [Finset.card_insert_of_notMem hxu,hcl.card_eq]⟩
  rw [Finset.coe_insert]
  exact (G.isNClique_iff.mp hcl).1.insert fun y hy _=> ha y hy
 rw [pow_succ',mul_assoc]
 exact hq.trans (mul_le_mul_of_nonneg_left hu' (by positivity))
end Kb
namespace Kb
def e8 {W J:Type} (G:SimpleGraph W) (v:J→ W) (targets:J→ Finset W)
  (I:Finset J) (p:J→ℝ) (b:aE W):ℝ:=
 ∑ i∈ I.filter (fun i=> b.dr G (v i) (targets i)),p i
def cW (t R K:ℕ):ℝ:=
 ((K:ℝ)^t*(1+(t:ℝ)*R*ch R (t-1)))⁻¹
lemma lc {K:ℕ} (t R:ℕ) (hk:0< K):0< cW t R K:=by
 unfold cW
 have:=iv R (t-1)
 positivity
variable {W J:Type} {G:SimpleGraph W} [DecidableRel G.Adj]
 {U S T A B:Finset W} {m z r t k e R n N h l K:ℕ}
 {w:W→ℝ} {L M H D C a b:ℝ}
variable {I:Finset J} {v:J→ W} {p:J→ℝ} {x y:W}
variable {targets:J→ Finset W}
omit [DecidableRel G.Adj] in
lemma vA (hu:U⊆S) (hcl:G.IsNClique t U) (ht:0< t):
  ∃ b:aE W,b.dP G t S∧b.bd=U:=by
 obtain ⟨x,hx⟩:=Finset.card_pos.mp (hcl.card_eq.symm ▸ ht:0< U.card)
 have he:(aE.mk x (U.erase x)).bd=U:=Finset.insert_erase hx
 exact ⟨_,⟨he.le.trans hu,Finset.notMem_erase _ _,he.symm ▸ hcl⟩,he⟩
omit [DecidableRel G.Adj] in
lemma o7 {b:aE W} {J':Finset J} (hp:∀ i∈ I,0≤ p i)
  (hJ:J'⊆I) (hf:∀ i∈ J',b.dr G (v i) (targets i))
  (hq:∑ i∈ I,p i≤(K:ℝ)^t*∑ i∈ J',p i) (hk:0< K) (R:ℕ):
  (1+(t:ℝ)*R*ch R (t-1))*(cW t R K*∑ i∈ I,p i)
   ≤ e8 G v targets I p b:=by
 have hc:=iv R (t-1)
 have hh:(1+(t:ℝ)*R*ch R (t-1))*(cW t R K*∑ i∈ I,p i)=
   (∑i∈ I,p i)/(K:ℝ)^t:=by
  unfold cW
  field_simp
 rw [hh]
 apply le_trans ((div_le_iff₀' (by positivity:(0:ℝ)< K^t)).mpr hq)
 exact Finset.sum_le_sum_of_subset_of_nonneg
  (fun i hi=> Finset.mem_filter.mpr ⟨hJ hi,hf i hi⟩)
  fun i hi _=> hp i (Finset.mem_filter.mp hi).1
omit [DecidableRel G.Adj] in
lemma xn (ht:0< t) (p:J→ℝ) (hp:∀ i∈ I,0≤ p i)
  (h:∀ b:aE W,b.dP G t S→
   (∑x∈ b.bd,w x)+e8 G v targets I p b< M):
  dN G S t w M:=by
 intro U hu hc
 obtain ⟨b,hb,rfl⟩:=vA hu hc ht
 exact le_trans (le_add_of_nonneg_right (show 0≤ e8 G v targets I p b from
  Finset.sum_nonneg fun _ hi=> hp _ (Finset.mem_filter.mp hi).1)) (h b hb).le
lemma xm (ht:0< t) (hl:0< l) (hm:4*l≤ m) (hR:m≤ R*l)
  (hs:t*m≤ S.card+l) (hc:S.card≤ t*m)
  (hd:∀ x∈ S,ae G x S≤ m) (hr:bq G m (4*l) S)
  (hw:∀ x∈ S,0≤ w x)
  (cr:dN G S t w ((∑x∈ S,w x)/m+H)):
  ∃ T⊆S,S.card< T.card+l∧∀ U⊆T,U.card=t→
   (∑x∈ S,w x)/m≤∑ x∈ U,w x+(t:ℝ)*R*ch R (t-1)*H:=by
 have mp:0< m:=by omega
 have sp:0< S.card:=by
  have:=Nat.le_mul_of_pos_left m ht
  omega
 obtain ⟨x,hx,hx'⟩:=Finset.exists_max_image S w (Finset.card_pos.mp sp)
 have tM:=yd (k:=t-1) (R:=R) (e:=t*m-S.card) mp
  (le_trans hR (Nat.mul_le_mul_left R (by omega))) (by rw [Nat.sub_add_cancel ht];omega)
  (by omega) hd hr hw (by rw [Nat.sub_add_cancel ht]; exact cr) hx hx'
 have hM:(m:ℝ)*((∑y∈ S,w y)/m+H) -∑y∈ S,w y=m*H:=by
  rw [mul_add,mul_div_cancel₀ _ (by positivity)]
  ring
 have hu:=tM.2
 rw [hM] at hu
 obtain ⟨T,hT,he,hw'⟩:=kR hu mp (C:=R) (z:=l) (by exact_mod_cast hR)
 refine ⟨T,hT,he,fun U hU bn=>?_⟩
 have hh:=Finset.sum_le_sum (s:=U) fun y hy=> hw' y (hU hy)
 rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.sum_const,
  nsmul_eq_mul,nsmul_eq_mul,bn,← Finset.mul_sum] at hh
 have hh':=Finset.sum_le_sum hx'
 rw [Finset.sum_const,nsmul_eq_mul] at hh'
 have he':=hh'.trans (mul_le_mul_of_nonneg_right (show (S.card:ℝ)≤(t:ℝ)*m by
  exact_mod_cast hc) (hw _ hx))
 apply (div_le_iff₀ (by positivity:(0:ℝ)< m)).mpr
 linarith only [hh,he']
lemma vB (ht:3≤ t) (hl:0< l) (hm:4*l≤ m) (hR:m≤ R*l)
  (hs:t*m≤ S.card+l) (hc:S.card≤ t*m)
  (hSB:S⊆B) (hd:∀ x∈ B,ae G x S≤ m) (hr:bq G m (4*l) S)
  (hw:∀ x∈ S,0≤ w x) (hp:∀ i∈ I,0≤ p i)
  (htg:∀ i∈ I,(targets i).card< t)
  (hv:∀ i∈ I,v i∈ B∧targets i⊆B):
  ∃ b:aE W,b.dP G t S∧
   (∑x∈ S,w x)/m+cW t R (t*R)*(∑i∈ I,p i)
    ≤ (∑x∈ b.bd,w x)+e8 G v targets I p b:=by
 by_contra! hn
 have hk:0< t*R:=Nat.mul_pos (by omega) (Nat.pos_of_mul_pos_right (by omega:0< R*l))
 have cr:=xn (by omega:0< t) p hp hn
 obtain ⟨T,hT,he,fn⟩:=xm (by omega:0< t) hl hm hR hs hc
  (fun x hx=> hd x (hSB hx)) hr hw cr
 have bn:T.card≤(t*R)*l:=by
  rw [mul_assoc]
  exact (Finset.card_le_card hT).trans (hc.trans (Nat.mul_le_mul_left _ hR))
 obtain ⟨b,hb,J',hj,hf,hq⟩:=ye ht hl hm bn (by omega) (hT.trans hSB)
  (fun x hx=>(cL G x hT).trans (hd x hx)) (hr.inherit hT le_rfl le_rfl) hp htg v hv
 have h₁:=o7 hp hj hf hq hk R
 have h₂:=fn _ hb.sub hb.clique.card_eq
 have h₃:=hn b ⟨hb.sub.trans hT,hb.ev,hb.clique⟩
 linarith only [h₁,h₂,h₃]
end Kb
namespace Ks.kT
variable {p v x y z a u:ℝ}
lemma qj (h:|u|≤1):Real.exp u≤1+u+u^2:=by
 have he:=(le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le h)
 linarith only [he]
end Ks.kT
namespace Ks.ec
variable {X I:Type*} {J:Finset I} {a B ρ τ:ℝ} {n k:ℕ}
 {P:Finset X→ Prop} {b:I→ℝ} {g:X→ I→ℝ}
lemma qk (hρ:0<ρ) (hB:ρ≤ B) (ha:|a-ρ|≤ B):
  Real.exp (ρ/B^2*(a-ρ))≤1+ρ/B^2*a:=by
 have hp:=hρ.trans_le hB
 have h:|ρ/B^2*(a-ρ)|≤1:=by
  rw [abs_mul,abs_of_pos (by positivity:0<ρ/B^2)]
  exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans (by
   rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul,sq B]
   exact mul_le_mul_of_nonneg_right hB hp.le)
 have hs:(ρ/B^2*(a-ρ))^2≤ρ/B^2*ρ:=by
  rw [mul_pow]
  have hh:(a-ρ)^2≤ B^2:=sq_le_sq.mpr (by rwa [abs_of_pos hp])
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans
   (le_of_eq (by field_simp))
 exact (kT.qj h).trans (by linarith only [hs])
def e5 {X I:Type*} (P:Finset X→ Prop) (n:ℕ) (J:Finset I)
  (b:I→ℝ) (g:X→ I→ℝ) (ρ B:ℝ):Prop:=
 ∀ A,P A→ A.card< n→∀ p:I→ℝ,(∀i∈ J,0≤ p i)→
  ∃ x∉A,P (insert x A)∧(∀i∈ J,|b i - g x i - ρ|≤ B)∧
   (∑i∈ J,p i*b i)≤∑ i∈ J,p i*g x i
def cO {X I:Type*} (b:I→ℝ) (g:X→ I→ℝ) (ρ B:ℝ)
  (A:Finset X) (i:I):=Real.exp (ρ/B^2*(A.card*(b i-ρ) -∑x∈ A,g x i))
lemma wp (hρ:0<ρ) (hB:ρ≤ B)
  {A:Finset X} {x:X} (hx:x∉A)
  (hs:∀ i∈ J,|b i - g x i - ρ|≤ B)
  (hg:(∑i∈ J,cO b g ρ B A i*b i)≤∑ i∈ J,cO b g ρ B A i*g x i):
  ∑ i∈ J,cO b g ρ B (insert x A) i≤∑ i∈ J,cO b g ρ B A i:=by
 let p:=cO b g ρ B A
 have ht (i) (hi:i∈ J):cO b g ρ B (insert x A) i≤
   p i+ρ/B^2*(p i*b i - p i*g x i):=by
  have h₁:cO b g ρ B (insert x A) i=
    p i*Real.exp (ρ/B^2*(b i-g x i-ρ)):=by
   unfold p cO
   rw [← Real.exp_add,Finset.card_insert_of_notMem hx,Finset.sum_insert hx,
    Nat.cast_add,Nat.cast_one]
   congr 1
   ring
  rw [h₁]
  exact (mul_le_mul_of_nonneg_left (qk hρ hB (hs i hi))
   (show 0≤ p i from (Real.exp_pos _).le)).trans (le_of_eq (by ring))
 apply (Finset.sum_le_sum ht).trans
 rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib]
 exact add_le_of_nonpos_right
  (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hg))
lemma e5.o9 (h:e5 P n J b g ρ B) (h₀:P ∅)
  (hρ:0<ρ) (hB:ρ≤ B) (hk:k≤ n):
  ∃ A,P A∧A.card=k∧∑ i∈ J,cO b g ρ B A i≤ J.card:=by
 induction k with
 | zero=> exact ⟨∅,h₀,rfl,by simp [cO]⟩
 | succ k ih=>
  obtain ⟨A,hA,ha,hs⟩:=ih (by omega)
  obtain ⟨x,hx,hx',gd,hw⟩:=h A hA (by omega) (cO b g ρ B A)
   fun _ _=>(Real.exp_pos _).le
  exact ⟨_,hx',by rw [Finset.card_insert_of_notMem hx,ha],
   (wp hρ hB hx gd hw).trans hs⟩
lemma e5.oi (h:e5 P n J b g ρ B) (h₀:P ∅)
  (hρ:0<ρ) (hB:ρ≤ B)
  (bn:(J.card:ℝ)≤ Real.exp (ρ/B^2*(n*ρ))):
  ∃ A,P A∧A.card=n∧∀ i∈ J,(n:ℝ)*(b i-2*ρ)≤∑ x∈ A,g x i:=by
 obtain ⟨A,hA,ha,hs⟩:=h.o9 h₀ hρ hB (le_refl n)
 refine ⟨A,hA,ha,fun i hi=>?_⟩
 have hh:=(Finset.single_le_sum (f:=cO b g ρ B A)
  (fun _ _=>(Real.exp_pos _).le) hi).trans (hs.trans bn)
 have hp:=hρ.trans_le hB
 have he:=le_of_mul_le_mul_left (Real.exp_le_exp.mp hh)
  (show 0<ρ/B^2 by positivity)
 rw [ha] at he
 linarith only [he]
end Ks.ec
namespace Kb
structure bG {W:Type} (G:SimpleGraph W) (B:Finset W)
  (t:ℕ) (Q:Finset (aE W)):Prop where
 ready:∀ b∈ Q,b.dP G t B
 disjoint:(Q:Set (aE W)).PairwiseDisjoint aE.bd
def aK {W:Type} (Q:Finset (aE W)):=Q.biUnion aE.bd
def cQ {W:Type} (B:Finset W) (t:ℕ):=
 B×ˢ (B.powerset.filter fun T=> T.card< t)
abbrev ej (W:Type):=W ⊕ (W×Finset W)
def cX {W:Type} (B:Finset W) (t:ℕ):Finset (ej W):=
 B.disjSum (cQ B t)
def d9 {W:Type} (G:SimpleGraph W) [DecidableRel G.Adj] (b:aE W):
  ej W→ℝ
 | .inl y=> ae G y b.bd
 | .inr j=> if b.dr G j.1 j.2 then 1 else 0
def d8 {W:Type} (G:SimpleGraph W) [DecidableRel G.Adj]
  (B:Finset W) (m:ℕ) (ρ γ:ℝ):ej W→ℝ
 | .inl y=>(ae G y B:ℝ)/m - ρ
 | .inr _=>γ
variable {W J:Type} {G:SimpleGraph W} [DecidableRel G.Adj]
 {U S T A B:Finset W} {m z r t k e R n N h l K:ℕ}
 {w:W→ℝ} {L M H D C a b:ℝ}
variable {I:Finset J} {v:J→ W} {p:J→ℝ} {x y:W}
variable {Q:Finset (aE W)} {b':aE W} {ρ γ:ℝ}
lemma fz {y:W}:
  (y,T)∈ cQ B t↔y∈ B∧T⊆B∧T.card< t:=by
 simp [cQ]
omit [DecidableRel G.Adj] in
lemma bG.subset (fq:bG G B t Q):aK Q⊆B:=by
 intro x hx
 obtain ⟨b,hb,hx⟩:=Finset.mem_biUnion.mp hx
 exact (fq.ready b hb).sub hx
omit [DecidableRel G.Adj] in
lemma bG.size (fq:bG G B t Q):(aK Q).card=t*Q.card:=by
 rw [aK,Finset.card_biUnion fq.disjoint,
  Finset.sum_congr rfl (fun b hb=>(fq.ready _ hb).clique.card_eq),
  Finset.sum_const,smul_eq_mul,mul_comm]
omit [DecidableRel G.Adj] in
lemma bG.et (fq:bG G B t Q) (ht:0< t)
  (hb:b'.dP G t (B \ aK Q)):b'∉Q∧bG G B t (insert b' Q):=by
 have hd:Disjoint b'.bd (aK Q):=
  Finset.disjoint_left.mpr fun _ hx=>(Finset.mem_sdiff.mp (hb.sub hx)).2
 have he (b) (h:b∈ Q):=Finset.disjoint_biUnion_right _ _ _ |>.mp hd b h
 refine ⟨fun h=>?_,?_,?_⟩
 ·have eq:=disjoint_self.mp (he _ h)
  have:=hb.clique.card_eq
  simp [eq] at this
  omega
 ·intro b h
  rcases Finset.mem_insert.mp h with rfl|h
  ·exact ⟨hb.sub.trans Finset.sdiff_subset,hb.ev,hb.clique⟩
  exact fq.ready _ h
 rw [Finset.coe_insert]
 exact fq.disjoint.insert fun b h _=> he b h
lemma bG.b1 (fq:bG G B t Q) (x:W):
  ae G x (aK Q)=∑ b∈ Q,ae G x b.bd:=by
 unfold aK ae
 rw [Finset.filter_biUnion,Finset.card_biUnion]
 exact fun i hi j hj hne=>(fq.disjoint hi hj hne).mono
  (Finset.filter_subset _ _) (Finset.filter_subset _ _)
omit [DecidableRel G.Adj] in
lemma xC (B:Finset W) (t:ℕ):
  (B.powerset.filter fun T=> T.card≤ t).card≤(B.card+1)^t:=by
 induction t with
 | zero=>
  have he:(B.powerset.filter fun T=> T.card≤0)={∅}:=by
   ext T
   simp
   exact fun he=> he ▸ Finset.empty_subset _
  rw [he]
  simp
 | succ k ih=>
  let A:=B.powerset.filter fun T=> T.card≤ k
  let F (x:W):=A.image (insert x)
  have ai:(B.powerset.filter fun T=> T.card≤ k+1)⊆A∪B.biUnion F:=by
   intro T h
   obtain ⟨ht,hc⟩:=Finset.mem_filter.mp h
   rcases T.eq_empty_or_nonempty with rfl|⟨x,hx⟩
   ·exact Finset.mem_union_left _ (by simp [A])
   have he:T.erase x∈ A:=Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans (Finset.mem_powerset.mp ht)),
     by have:=Finset.card_erase_add_one hx; omega⟩
   exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,Finset.mem_powerset.mp ht hx,
    Finset.mem_image.mpr ⟨_,he,Finset.insert_erase hx⟩⟩)
  have hh:(B.biUnion F).card≤ B.card*A.card:=by
   apply Finset.card_biUnion_le.trans
   simpa only [Finset.sum_const,smul_eq_mul] using
    (Finset.sum_le_sum (s:=B) fun x _=>(show (F x).card≤ A.card from Finset.card_image_le))
  apply (Finset.card_le_card ai).trans
  rw [pow_succ',add_mul,one_mul,add_comm (_*_)]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add ih (hh.trans (Nat.mul_le_mul_left _ ih)))
lemma lf (B:Finset W) (t:ℕ):
  (cX B t).card≤ B.card+B.card*(B.card+1)^t:=by
 rw [cX,Finset.card_disjSum,cQ,Finset.card_product]
 exact Nat.add_le_add_left (Nat.mul_le_mul_left _
  ((Finset.card_le_card (Finset.monotone_filter_right _ (fun _ _ h=> Nat.le_of_lt h))).trans
   (xC B t))) _
end Kb
namespace Kb
def gw {W:Type} (G:SimpleGraph W) [DecidableRel G.Adj] (B:Finset W)
  (p:ej W→ℝ) (x:W):=∑ y∈ B,if ¬ G.Adj y x then p (.inl y) else 0
variable {W J:Type} {G:SimpleGraph W} [DecidableRel G.Adj]
 {U S T A B:Finset W} {m z r t k e R n N h l K:ℕ}
 {w:W→ℝ} {L M H D C a b:ℝ}
variable {I:Finset J} {v:J→ W} {p:J→ℝ} {x y:W}
variable {Q:Finset (aE W)} {b':aE W} {ρ γ:ℝ}
variable {P:ej W→ℝ}
lemma n5 (G:SimpleGraph W) [DecidableRel G.Adj] (B S:Finset W) (P:ej W→ℝ):
  ∑ x∈ S,gw G B P x=∑ y∈ B,P (.inl y)*ae G y S:=by
 unfold gw
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro y hy
 rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm,ae]
lemma w4 (G:SimpleGraph W) [DecidableRel G.Adj] (B:Finset W)
  (t:ℕ) (P:ej W→ℝ) (b:aE W):
  ∑ j∈ cX B t,P j*d9 G b j=
   (∑x∈ b.bd,gw G B P x)+
    e8 G Prod.fst Prod.snd (cQ B t) (fun j=> P (.inr j)) b:=by
 rw [cX,Finset.sum_disjSum,n5,e8,Finset.sum_filter]
 simp only [d9,mul_ite,mul_one,mul_zero]
lemma w5 (hp:∀ j∈ cX B t,0≤ P j) (hs:S⊆B)
  (hm:0< m) (hl:((B \ S).card:ℝ)≤ m*ρ) (G:SimpleGraph W) [DecidableRel G.Adj]:
  ∑ j∈ cX B t,P j*d8 G B m ρ γ j≤
   (∑x∈ S,gw G B P x)/m+γ*(∑j∈ cQ B t,P (.inr j)):=by
 rw [cX,Finset.sum_disjSum,n5,div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
 apply add_le_add
 ·refine Finset.sum_le_sum fun y hy=>?_
  rw [d8,mul_assoc,← div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (hp _ (Finset.inl_mem_disjSum.mpr hy))
  have he:=eU G y (show Disjoint (B \ S) S from Finset.sdiff_disjoint)
  rw [Finset.sdiff_union_of_subset hs] at he
  have hh:ae G y B≤(B \ S).card+ae G y S:=
   he.ge.trans (Nat.add_le_add_right (Finset.card_filter_le _ _) _)
  have yH:(ae G y B:ℝ)≤(m:ℝ)*ρ+ae G y S:=
   le_trans (by exact_mod_cast hh) (add_le_add_left hl _)
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
  linarith
 ·exact le_of_eq (Finset.sum_congr rfl fun _ _=> mul_comm _ _)
lemma lb {t R:ℕ} (hR:0< R) (ht:0< t):
  cW t R (t*R)≤1:=by
 have h₁:(1:ℝ)≤((t*R:ℕ):ℝ):=by exact_mod_cast Nat.mul_pos ht hR
 have h₂:=one_le_pow₀ h₁ (n:=t)
 have h₃:=iv R (t-1)
 exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le h₂
  (le_add_of_nonneg_right (by positivity)))
lemma xu (hr:0≤ρ) (hr':ρ≤1) (hγ:0≤γ) (hγ':γ≤1)
  (hm:0< m) (hd:∀ x∈ B,ae G x B≤ m) (hb:b'.dP G t S):
  ∀ i∈ cX B t,|d8 G B m ρ γ i - d9 G b' i - ρ|≤(t:ℝ)+3:=by
 rintro (x|j) hi
 ·rw [d8,d9,abs_le]
  have h₁:(ae G x B:ℝ)/m≤1:=(div_le_one (by positivity)).mpr
   (by exact_mod_cast hd _ (Finset.inl_mem_disjSum.mp hi))
  have h₂:(ae G x b'.bd:ℝ)≤ t:=by
   exact_mod_cast (Finset.card_filter_le _ _).trans hb.clique.card_eq.le
  have h₃:(0:ℝ)≤(ae G x B:ℝ)/m:=by positivity
  constructor<;> linarith [Nat.cast_nonneg (α:=ℝ) (ae G x b'.bd)]
 rw [d8,d9,abs_le]
 split<;> constructor<;> linarith [Nat.cast_nonneg (α:=ℝ) t]
end Kb
namespace Kb
variable {W J:Type} {G:SimpleGraph W} [DecidableRel G.Adj]
 {U S T A B:Finset W} {m z r t k e R n N h l K:ℕ}
 {w:W→ℝ} {L M H D C a b:ℝ}
variable {I:Finset J} {v:J→ W} {p:J→ℝ} {x y:W}
variable {Q:Finset (aE W)} {b':aE W} {ρ γ:ℝ}
structure gC (G:SimpleGraph W) [DecidableRel G.Adj] (B:Finset W)
  (t m l R n:ℕ) (ρ:ℝ):Prop where
 order:3≤ t
 pos:0< l
 tiny:4*l≤ m
 aO:m≤ R*l
 perturb:0<ρ
 upper:ρ≤1
 size:B.card≤ t*m
 enough:t*m+t*n≤ B.card+l
 cost:((t*n:ℕ):ℝ)≤ m*ρ
 degree:∀ x∈ B,ae G x B≤ m
 robust:bq G m (4*l) B
variable (cap:gC G B t m l R n ρ)
include cap
lemma gC.xg:ec.e5 (bG G B t) n (cX B t)
  (d8 G B m ρ (cW t R (t*R))) (d9 G) ρ ((t:ℝ)+3):=by
 intro Q fq hn P hp
 let S:=B \ aK Q
 have ai:S⊆B:=Finset.sdiff_subset
 have ht:0< t:=lt_of_lt_of_le (by decide) cap.order
 have hm:0< m:=by have:=cap.pos; have:=cap.tiny; omega
 have hr:0< R:=Nat.pos_of_mul_pos_right (hm.trans_le cap.aO)
 have bn:(aK Q).card≤ t*n:=fq.size.le.trans (Nat.mul_le_mul_left _ hn.le)
 have hs:t*m≤ S.card+l:=by
  have bv:S.card+(aK Q).card=B.card:=Finset.card_sdiff_add_card_eq_card fq.subset
  have:=cap.enough
  omega
 have hc:S.card≤ t*m:=(Finset.card_le_card ai).trans cap.size
 have h₁ (x) (_:x∈ S):0≤ gw G B P x:=Finset.sum_nonneg fun y hy=> by
  split
  ·exact hp _ (Finset.inl_mem_disjSum.mpr hy)
  exact le_rfl
 obtain ⟨b,hb,hw⟩:=vB (v:=Prod.fst) (targets:=Prod.snd) cap.order cap.pos
  cap.tiny cap.aO hs hc ai (fun y hy=>(cL G y ai).trans (cap.degree y hy))
  (cap.robust.inherit ai le_rfl le_rfl) h₁
  (fun j hj=> hp _ (Finset.inr_mem_disjSum.mpr (show j∈ cQ B t from hj)))
  (fun j hj=>(fz.mp hj).2.2)
  (fun j hj=>⟨(fz.mp hj).1,(fz.mp hj).2.1⟩)
 obtain ⟨hn',fq'⟩:=fq.et ht hb
 refine ⟨b,hn',fq',xu cap.perturb.le cap.upper
  (lc _ _ (Nat.mul_pos ht hr)).le (lb hr ht) hm cap.degree hb,?_⟩
 rw [w4]
 apply le_trans (w5 hp ai hm _ G) hw
 apply le_trans _ cap.cost
 have hle:B \ S⊆aK Q:=by
  intro x hx
  obtain ⟨h₁,h₂⟩:=Finset.mem_sdiff.mp hx
  exact Classical.byContradiction fun h=> h₂ (Finset.mem_sdiff.mpr ⟨h₁,h⟩)
 exact_mod_cast (Finset.card_le_card hle).trans bn
lemma gC.choose (bn:((cX B t).card:ℝ)≤ Real.exp (ρ/((t:ℝ)+3)^2*(n*ρ))):
  ∃ Q,bG G B t Q∧Q.card=n∧
   (∀y∈ B,(n:ℝ)*((ae G y B:ℝ)/m-3*ρ)≤ ae G y (aK Q))∧
   ∀ v∈ B,∀ T⊆B,T.card< t→
    (n:ℝ)*(cW t R (t*R)-2*ρ)≤(Q.filter fun b=> b.dr G v T).card:=by
 have ht:ρ≤(t:ℝ)+3:=by linarith [cap.upper,Nat.cast_nonneg (α:=ℝ) t]
 obtain ⟨Q,fq,he,h⟩:=cap.xg.oi ⟨by simp,by simp⟩ cap.perturb ht bn
 refine ⟨Q,fq,he,fun y hy=>?_,fun y hy T hT ht=>?_⟩
 ·have hh:=h _ (Finset.inl_mem_disjSum.mpr hy)
  simp only [d8,d9] at hh
  rw [fq.b1,Nat.cast_sum]
  linarith only [hh]
 ·have hh:=h _ (Finset.inr_mem_disjSum.mpr (fz.mpr ⟨hy,hT,ht⟩))
  simp only [d8,d9] at hh
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at hh
  exact hh
end Kb
namespace Ks.ec
lemma ws (k:ℕ) {a:ℝ} (ha:0< a) (C:ℝ):
  ∃ n₀:ℕ,∀ n:ℕ,n₀≤ n→ C*(n:ℝ)^k≤ Real.exp (a*n):=by
 obtain ⟨n₀,h⟩:=exists_nat_gt (C*(Nat.factorial (k+1):ℝ)/a^(k+1))
 refine ⟨n₀,fun n hn=>?_⟩
 have h₁:=(div_lt_iff₀ (by positivity:0< a^(k+1))).mp
  (h.trans_le (show (n₀:ℝ)≤ n by exact_mod_cast hn))
 have h₂:0≤ a*(n:ℝ):=by positivity
 have hh:=Real.sum_le_exp_of_nonneg h₂ (k+2)
 apply le_trans _ ((Finset.single_le_sum
  (f:=fun j:ℕ=>(a*n)^j/(Nat.factorial j:ℝ)) (fun _ _=> by positivity)
  (Finset.mem_range.mpr (show k+1< k+2 by omega))).trans hh)
 rw [le_div_iff₀ (by positivity),mul_pow,pow_succ (n:ℝ)]
 linarith only [mul_le_mul_of_nonneg_right h₁.le (show 0≤(n:ℝ)^k by positivity)]
lemma n1 (k K:ℕ) {a:ℝ} (ha:0< a):
  ∃ n₀:ℕ,∀ n:ℕ,n₀≤ n→∀ m:ℕ,m≤ K*n→
   ((m+m*(m+1)^k:ℕ):ℝ)≤ Real.exp (a*n):=by
 obtain ⟨N,hN⟩:=ws (k+1) ha (↑(2*(K+1)^(k+1):ℕ))
 refine ⟨N+1,fun n hn m hm=> le_trans ?_ (hN n (by omega))⟩
 have hp:1≤(m+1)^k:=Nat.one_le_pow _ _ (by omega)
 have hb:m+1≤(K+1)*n:=by rw [add_mul,one_mul]; omega
 have hh:m+m*(m+1)^k≤2*((K+1)*n)^(k+1):=by
  have hl:=Nat.mul_le_mul_left m hp
  rw [mul_one] at hl
  rw [pow_succ',two_mul]
  have hq:=Nat.mul_le_mul (show m≤(K+1)*n by omega) (Nat.pow_le_pow_left hb k)
  omega
 rw [mul_pow,← mul_assoc] at hh
 exact_mod_cast hh
end Ks.ec
namespace Kb
structure fO (t Z R K n₀:ℕ) (ρ:ℝ):Prop where
 degree:3≤ t
 cR:0< Z
 aO:R=4*(8*Z)
 length:8*Z*(2*t)≤ K
 fraction:(t:ℝ)≤ K*ρ
 rate:0<ρ
 unit:ρ≤1
 tolerance:5*(t:ℝ)^2*ρ+2*ρ≤ cW t R (t*R)
 kQ:∀ n m:ℕ,n₀≤ n→ m≤ t*(2*K)*n→
  ((m+m*(m+1)^t:ℕ):ℝ)≤ Real.exp (ρ/((t:ℝ)+3)^2*(n*ρ))
variable {W J:Type} {G:SimpleGraph W} [DecidableRel G.Adj]
 {U S T A B:Finset W} {m z r t k e R n N h l K:ℕ}
 {w:W→ℝ} {L M H D C a b:ℝ}
variable {I:Finset J} {v:J→ W} {p:J→ℝ} {x y:W}
variable {Q:Finset (aE W)} {b':aE W} {ρ γ:ℝ}
variable {Z H' n₀:ℕ}
lemma wV (ht:3≤ t) (hZ:0< Z):
  ∃ (R K n₀:ℕ) (ρ:ℝ),fO t Z R K n₀ ρ:=by
 let R:=4*(8*Z)
 have hR:0< R:=by unfold R; positivity
 let γ:=cW t R (t*R)
 have hp:0<γ:=lc _ _ (Nat.mul_pos (by omega) hR)
 have hu:γ≤1:=lb hR (by omega)
 let ρ:=γ/(5*(t:ℝ)^2+2)
 have hρ:0<ρ:=by unfold ρ; positivity
 have hγ:5*(t:ℝ)^2*ρ+2*ρ=γ:=by
  rw [← add_mul]
  exact mul_div_cancel₀ _ (by positivity)
 have hle:ρ≤1:=by
  linarith [show 0≤5*(t:ℝ)^2*ρ by positivity]
 obtain ⟨u,hu⟩:=exists_nat_gt ((t:ℝ)/ρ)
 let K:=max u (8*Z*(2*t))
 have hK:(t:ℝ)≤ K*ρ:=(div_le_iff₀ hρ).mp
  (hu.le.trans (by exact_mod_cast (le_max_left _ _:u≤ K)))
 obtain ⟨n₀,h₀⟩:=ec.n1 t (t*(2*K))
  (show 0<ρ/((t:ℝ)+3)^2*ρ by positivity)
 refine ⟨R,K,n₀,ρ,ht,hZ,rfl,le_max_right _ _,hK,hρ,hle,hγ.le,
  fun n m hn hm=>?_⟩
 rw [mul_comm (n:ℝ),← mul_assoc]
 exact h₀ n hn m hm
variable (r₀:fO t Z R K n₀ ρ)
include r₀
lemma fO.xB (hn:n=N/K) (hl:l=N/(8*Z)) (hp:0< n)
  (hh:(h:ℝ)≤ n*ρ) (hz:N≤ Z*z):
  0< l∧4*l≤ z∧4*l≤ N∧N+h≤ R*l∧n< N∧
  t*(N+h)+t*n≤ t*N+l∧((t*n:ℕ):ℝ)≤(N+h:ℕ)*ρ∧t*N≤ t*(2*K)*n:=by
 have hZ:=r₀.cR
 have ht:=r₀.degree
 have hk:=r₀.length
 have hk':0< K:=lt_of_lt_of_le (by positivity) hk
 have hs:K*n≤ N∧N< K*(n+1):=by
  rw [hn]
  exact ⟨Nat.mul_div_le _ _,by rw [mul_comm];exact (Nat.div_lt_iff_lt_mul hk').mp (by omega)⟩
 have he:(8*Z)*l≤ N∧N<(8*Z)*(l+1):=by
  rw [hl]
  exact ⟨Nat.mul_div_le _ _,by rw [mul_comm];exact
   (Nat.div_lt_iff_lt_mul (by positivity:0<8*Z)).mp (by omega)⟩
 have gf:2*t*n≤ l:=by
  rw [hl,Nat.le_div_iff_mul_le (by positivity),mul_comm,← mul_assoc]
  exact (Nat.mul_le_mul_right n hk).trans hs.1
 have h₁:=Nat.mul_le_mul_right n ht
 rw [mul_assoc 2 t n] at gf
 have h₂:h≤ n:=by
  have:=hh.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) r₀.unit)
  exact_mod_cast this
 have h₃:=Nat.mul_le_mul_left t h₂
 have hu:8*l≤ N:=(Nat.mul_le_mul_right l (Nat.le_mul_of_pos_right 8 hZ)).trans he.1
 have h₄:N≤2*((8*Z)*l):=by
  have:=Nat.mul_le_mul_left (8*Z) (show l+1≤2*l by omega)
  rw [mul_left_comm] at this
  omega
 refine ⟨by omega,?_,by omega,?_,by omega,?_,?_,?_⟩
 ·exact Nat.le_of_mul_le_mul_left (show Z*(4*l)≤ Z*z by
   rw [mul_left_comm]
   have:=he.1.trans hz
   rw [mul_assoc] at this
   omega) hZ
 ·rw [r₀.aO,mul_assoc]
  omega
 ·rw [mul_add]
  omega
 ·have hh':=Nat.cast_le (α:=ℝ) |>.mpr (hs.1.trans (Nat.le_add_right N h))
  rw [Nat.cast_mul] at hh' ⊢
  exact (mul_le_mul_of_nonneg_right r₀.fraction (Nat.cast_nonneg _)).trans
   (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hh' r₀.rate.le)
 ·rw [mul_assoc t]
  apply Nat.mul_le_mul_left
  have:=Nat.mul_le_mul_left K (show n+1≤2*n by omega)
  rw [mul_left_comm,← mul_assoc] at this
  omega
end Kb
namespace Kb
structure gL {W:Type} (G:SimpleGraph W) [DecidableRel G.Adj]
  (B:Finset W) (t N e:ℕ) (Q:Finset (aE W)):Prop where
 fleet:bG G B t Q
 small:Q.card< N
 degree:∀ y∈ B,ae G y (B \ aK Q)≤(N-Q.card)+e
 ready:∀ v∈ B,∀ T⊆B,T.card< t→
  t^2*e≤(Q.filter fun b=> b.dr G v T).card
variable {W J:Type} {G:SimpleGraph W} [DecidableRel G.Adj]
 {U S T A B:Finset W} {m z r t k e R n N h l K:ℕ}
 {w:W→ℝ} {L M H D C a b:ℝ}
variable {I:Finset J} {v:J→ W} {p:J→ℝ} {x y:W}
variable {Q:Finset (aE W)} {b':aE W} {ρ γ:ℝ}
variable {Z H' n₀:ℕ}
lemma w9 {u j:ℕ} (hn:n< N) (hu:u+j≤ N+h)
  (hl:(n:ℝ)*(((u+j:ℕ):ℝ)/(N+h:ℕ) - 3*ρ)≤ j):
  u≤ N-n+(h+⌈3*(n:ℝ)*ρ⌉₊):=by
 have hn':(n:ℝ)< N:=by exact_mod_cast hn
 have h₁:(u:ℝ)+j≤(N:ℝ)+h:=by exact_mod_cast hu
 have h₂:(n:ℝ)≤ N+h:=by linarith [Nat.cast_nonneg (α:=ℝ) h]
 have hh:=mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr h₂)
 push_cast at hl
 have bD:0<(N:ℝ)+h:=by linarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) h]
 have h₃:=mul_le_mul_of_nonneg_left hl bD.le
 field_simp at h₃
 have h₄:(u:ℝ)≤ N - (n:ℝ)+(h+3*n*ρ):=by
  apply le_of_mul_le_mul_left _ bD
  linarith only [hh,h₃]
 have h₅:=h₄.trans (add_le_add_right
  (add_le_add_right (Nat.le_ceil (3*(n:ℝ)*ρ)) (h:ℝ)) ((N:ℝ) - n))
 exact_mod_cast (by rw [← Nat.cast_sub hn.le] at h₅; exact h₅:
  (u:ℝ)≤(↑(N-n:ℕ):ℝ)+(h+(⌈3*(n:ℝ)*ρ⌉₊:ℝ)))
lemma xQ {u:ℕ} (hh:(h:ℝ)≤ n*ρ) (hp:1≤ h)
  (ht:5*(t:ℝ)^2*ρ+2*ρ≤γ) (hu:(n:ℝ)*(γ-2*ρ)≤ u):
  t^2*(h+⌈3*(n:ℝ)*ρ⌉₊)≤ u:=by
 have h₁:(1:ℝ)≤ h:=by exact_mod_cast hp
 have h₂:=Nat.ceil_lt_add_one (show 0≤3*(n:ℝ)*ρ by linarith)
 have h₃:(h:ℝ)+⌈3*(n:ℝ)*ρ⌉₊≤5*n*ρ:=by linarith
 have h₄:=mul_le_mul_of_nonneg_left h₃ (sq_nonneg (t:ℝ))
 have h₅:=mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) n)
 exact_mod_cast (show (t:ℝ)^2*(h+(⌈3*(n:ℝ)*ρ⌉₊:ℝ))≤ u by linarith only [hu,h₄,h₅])
lemma fO.xO (r₀:fO t Z R K n₀ ρ) (hn:n=N/K) (hp:1≤ h)
  (h₀:n₀≤ n) (hh:(h:ℝ)≤ n*ρ) (hz:N≤ Z*z) (hc:B.card=t*N)
  (hd:∀ x∈ B,ae G x B≤ N+h) (hr:bq G (N+h) z B):
  ∃ Q e,gL G B t N e Q:=by
 have bD:0< n:=Nat.pos_of_ne_zero (by intro h'; simp [h'] at hh; omega)
 obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩:=r₀.xB hn rfl bD hh hz
 have cr:gC G B t (N+h) (N/(8*Z)) R n ρ:=by
  refine ⟨r₀.degree,h₁,by omega,h₄,r₀.rate,r₀.unit,?_,?_,h₇,hd,
   hr.inherit (Finset.Subset.refl _) h₂ (by omega)⟩
  ·rw [hc]; exact Nat.mul_le_mul_left _ (by omega)
  rw [hc]; exact h₆
 have gd:=(Nat.cast_le (α:=ℝ)).mpr (lf B t)
 obtain ⟨Q,fq,hq,aN,tu⟩:=cr.choose (gd.trans
  (r₀.kQ n B.card h₀ (by rw [hc];exact h₈)))
 refine ⟨Q,h+⌈3*(n:ℝ)*ρ⌉₊,fq,by omega,fun y hy=>?_,fun v hv T hT ht=>
  xQ hh hp r₀.tolerance (tu v hv T hT ht)⟩
 have he:=eU G y (show Disjoint (B \ aK Q) (aK Q) from Finset.sdiff_disjoint)
 rw [Finset.sdiff_union_of_subset fq.subset] at he
 rw [hq]
 apply w9 h₅ (he.le.trans (hd y hy))
 rw [he]
 exact aN y hy
lemma qg (ht:3≤ t) (hZ:0< Z):
  ∃ C:ℕ,∀ (W:Type) (G:SimpleGraph W) [DecidableRel G.Adj]
   (B:Finset W) (N h z:ℕ),1≤ h→ C*h≤ N→ N≤ Z*z→
   B.card=t*N→(∀x∈ B,ae G x B≤ N+h)→ bq G (N+h) z B→
   ∃ Q e,gL G B t N e Q:=by
 obtain ⟨R,K,n₀,ρ,r⟩:=wV ht hZ
 obtain ⟨H,hH⟩:=exists_nat_gt (1/ρ)
 have bD:=r.rate
 have hp:0< K:=lt_of_lt_of_le (by positivity) r.length
 refine ⟨K*(n₀+H),?_⟩
 intro W G _ B N h z hh hN hz hc hd hr
 have h₁:(n₀+H)*h≤ N/K:=by
  rw [Nat.le_div_iff_mul_le hp,mul_comm,← mul_assoc]
  exact hN
 rw [add_mul] at h₁
 have h₂:=Nat.le_mul_of_pos_right n₀ hh
 refine r.xO rfl hh (by omega) ?_ hz hc hd hr
 have h₃:=(div_lt_iff₀ bD).mp hH
 have h₄:(H:ℝ)*h≤(↑(N/K:ℕ):ℝ):=by exact_mod_cast (show H*h≤ N/K by omega)
 linarith only [mul_le_mul_of_nonneg_right h₄ bD.le,
  mul_le_mul_of_nonneg_left h₃.le (Nat.cast_nonneg (α:=ℝ) h)]
end Kb
namespace Kb
open Ks.b3
variable {W:Type} {G:SimpleGraph W} [DecidableRel G.Adj]
 {U S T A B:Finset W} {m z r t k e R n N h:ℕ}
 {w:W→ℝ} {L M H D C a b:ℝ}
variable {Q:Finset (aE W)} {b':aE W} {D' F:Finset W} {x y:W}
lemma oJ [Fintype W] (G:SimpleGraph W) [DecidableRel G.Adj]
  (U:Finset W) (x:↥U):(b8 G U).degree x+1=ae G x.val U:=by
 have he:am.aL G x.val∩U=insert x.val (U.filter (G.Adj x.val)):=by
  ext y
  simp only [Finset.mem_inter,am.bz,Finset.mem_insert,Finset.mem_filter]
  have:=x.property
  grind
 have hh:=ja G U x
 rw [he,Finset.card_insert_of_notMem (by simp)] at hh
 have:=bj G x.val U
 unfold aq at this
 omega
omit [DecidableRel G.Adj] in
lemma qs {L:Fin (N+e)→ℕ}
  (hc:∑ i,L i=t*N) (he:∀ i j,L i≤ L j+1) (ht:0< t):
  let F:=Finset.univ.filter fun i=> L i=t
  F.card≤ N∧N≤ F.card+t*e:=by
 intro F
 have hb (i):L i≤ t:=by
  by_contra! hn
  have h (j) (_:j∈ Finset.univ):t+(if i=j then 1 else 0)≤ L j:=by
   have:=he i j
   split
   ·rename_i h; subst j;omega
   omega
  have hh:=Finset.sum_le_sum h
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Finset.card_univ,
   Fintype.card_fin,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,hc] at hh
  rw [add_mul,mul_comm N] at hh
  omega
 constructor
 ·have hlo:∑ i∈ F,L i≤∑ i,L i:=
   Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=> Nat.zero_le _)
  rw [Finset.sum_congr rfl (fun i hi=>(Finset.mem_filter.mp hi).2),
   Finset.sum_const,smul_eq_mul,hc,mul_comm t] at hlo
  exact Nat.le_of_mul_le_mul_right hlo ht
 have hle (i) (_:i∈ Finset.univ):
   L i+1≤ t+(if L i=t then 1 else 0):=by
  have:=hb i
  split<;> omega
 have hh:=Finset.sum_le_sum hle
 rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hc,← Finset.sum_filter,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
  smul_eq_mul,smul_eq_mul,smul_eq_mul,add_mul N e t,mul_comm N t,mul_comm e t] at hh
 change t*N+(N+e)*1≤ t*N+t*e+F.card*1 at hh
 omega
lemma oK [Fintype W] (hn:0< N) (ht:0< t) (hu:U.card=t*N)
  (hm:∀ x∈ U,ae G x U≤ N+e):
  ∃ S⊆U,∃ k,bm G t k S∧k≤ N∧N≤ k+t*e:=by
 have hd (x:↥U):(b8 G U).degree x< N+e:=
  (oJ G U x).le.trans (hm _ x.property)
 obtain ⟨c,hc⟩:=Equitable.jf (by omega) hd
 let L (i):=(Equitable.aR c i).card
 let F:=Finset.univ.filter fun i=> L i=t
 let incl:↥U ↪ W:=⟨Subtype.val,Subtype.val_injective⟩
 let C (j:↥F):=(Equitable.aR c j.val).map incl
 have hn':∑ i,L i=t*N:=(Equitable.xM c).trans ((Fintype.card_coe _).trans hu)
 obtain ⟨hf,hf'⟩:=qs hn' hc ht
 have ai (j:↥F):C j⊆U:=by
  intro y hy
  obtain ⟨x,_,rfl⟩:=Finset.mem_map.mp hy
  exact x.property
 have a6 (i j:↥F) (h:i≠j):Disjoint (C i) (C j):=by
  refine Finset.disjoint_left.mpr fun y hi hj=>?_
  obtain ⟨x,hx,rfl⟩:=Finset.mem_map.mp hi
  exact Finset.disjoint_left.mp (Equitable.gR c
   (show i.val≠j.val from fun e=> h (Subtype.ext e))) hx (by simpa [C] using hj)
 have hcl (i:↥F):G.IsNClique t (C i):=by
  refine G.isNClique_iff.mpr ⟨?_,(Finset.card_map _).trans (Finset.mem_filter.mp i.property).2⟩
  intro x hx y hy hne
  obtain ⟨x,hxi,rfl⟩:=Finset.mem_map.mp hx
  obtain ⟨y,hyi,rfl⟩:=Finset.mem_map.mp hy
  exact Classical.byContradiction fun h=>
   Equitable.kj c i.val hxi hyi (fun e=> hne (congrArg incl e))
    ((G.compl_adj _ _).mpr ⟨hne,h⟩)
 let S:=Finset.univ.biUnion C
 have hS:S⊆U:=Finset.biUnion_subset.mpr fun i _=> ai i
 refine ⟨S,hS,F.card,⟨?_,?_⟩,hf,hf'⟩
 ·unfold S
  rw [Finset.card_biUnion (fun i _ j _ h=> a6 i j h),
   Finset.sum_congr rfl (fun i _=>(hcl i).card_eq),Finset.sum_const,
   Finset.card_univ,Fintype.card_coe,smul_eq_mul]
 obtain ⟨u,rfl⟩:∃ u,t=u+1:=⟨t-1,by omega⟩
 exact gT (C:=C) (Fintype.card_coe F) (fun i=>
  ⟨Finset.subset_biUnion_of_mem C (Finset.mem_univ i),hcl i⟩) a6
end Kb
namespace Kb
def fJ {W:Type} (G:SimpleGraph W) (B:Finset W)
  (Q:Finset (aE W)) (t k:ℕ):=
 ∀ v∈ B,∀ T⊆B,T.card< t→ k≤(Q.filter fun b=> b.dr G v T).card
variable {W:Type} {G:SimpleGraph W} 
 {U S T A B:Finset W} {m z r t k e R n N h:ℕ}
 {w:W→ℝ} {L M H D C a b:ℝ}
variable {Q:Finset (aE W)} {b':aE W} {D' F:Finset W} {x y:W}
lemma fJ.erase (h:fJ G B Q t (k+1)) (b:aE W):
  fJ G B (Q.erase b) t k:=by
 intro v hv S hs ht
 have hh:=h v hv S hs ht
 rw [Finset.filter_erase]
 by_cases hb:b∈ Q.filter fun b=> b.dr G v S
 ·have:=Finset.card_erase_add_one hb
  omega
 rw [Finset.erase_eq_of_notMem hb]
 omega
lemma bG.take (h:bG G B t Q) (hb:b'∈ Q):
  bG G B t (Q.erase b')∧Disjoint b'.bd (aK (Q.erase b'))∧
   b'.bd∪aK (Q.erase b')=aK Q:=by
 have es:=Finset.erase_subset b' Q
 refine ⟨⟨fun i hi=> h.ready i (es hi),fun i hi j hj he=> h.disjoint (es hi) (es hj) he⟩,
  (Finset.disjoint_biUnion_right _ _ _).mpr (fun b hb'=>
   h.disjoint hb (es hb') (Finset.mem_erase.mp hb').1.symm),?_⟩
 rw [aK,aK,← Finset.biUnion_insert,Finset.insert_erase hb]
lemma bG.xX (h:bG G B t Q) (ht:0< t):
  bm G t Q.card (aK Q):=by
 obtain ⟨r,rfl⟩:∃ r,t=r+1:=⟨t-1,by omega⟩
 refine ⟨h.size.trans (mul_comm _ _),gT (C:=fun i:↥Q=> i.val.bd)
  (Fintype.card_coe Q) ?_ ?_⟩
 ·exact fun i=>⟨Finset.subset_biUnion_of_mem _ i.property,(h.ready _ i.property).clique⟩
 exact fun i j hn=> h.disjoint i.property j.property fun he=> hn (Subtype.ext he)
lemma bm.add (h:bm G t k U) (ht:0< t) (h':bm G t r T)
  (hd:Disjoint U T):bm G t (k+r) (U∪T):=by
 obtain ⟨r,rfl⟩:∃ r,t=r+1:=⟨t-1,by omega⟩
 exact h.join h' hd
lemma aE.jg (hb:b'.dP G t B) (hf:b'.dr G x T)
  (ht:G.IsClique T) (hd:Disjoint T b'.bd):
  G.IsNClique t (insert x b'.a8)∧G.IsClique (insert b'.aV T:Finset W)∧
   (insert b'.aV T).card=T.card+1:=by
 have he:x∉b'.a8:=fun hx=>(hf.2 x hx).ne rfl
 have tv:b'.aV∉T:=Finset.disjoint_right.mp hd (Finset.mem_insert_self _ _)
 have hcl:=(G.isNClique_iff.mp hb.clique).1
 have hl:G.IsClique b'.a8:=
  hcl.subset (show (b'.a8:Set W)⊆b'.bd from fun _ hy=>
   Finset.mem_insert_of_mem hy)
 refine ⟨G.isNClique_iff.mpr ⟨?_,?_⟩,?_,Finset.card_insert_of_notMem tv⟩
 ·rw [Finset.coe_insert]
  exact hl.insert fun y hy _=> hf.2 y hy
 ·rw [Finset.card_insert_of_notMem he,← Finset.card_insert_of_notMem hb.ev]
  exact hb.clique.card_eq
 rw [Finset.coe_insert]
 exact ht.insert fun y hy _=> hf.1 y hy
end Kb
namespace Kb
variable {W:Type} {G:SimpleGraph W} 
 {U S T A B:Finset W} {m z r t k e R n N h:ℕ}
 {w:W→ℝ} {L M H D C a b:ℝ}
variable {Q:Finset (aE W)} {b':aE W} {F:Finset W} {x y:W}
lemma pz (ht:0< t) (hc:T.card≤ t)
  (hcl:G.IsClique T) (hd:Disjoint (aK Q∪A) T)
  (hs:A.card+T.card=k*t)
  (ih:∀ T'⊆T,T'.card< t→∀ r,A.card+T'.card=r*t→
   bm G t (Q.card+r) (aK Q∪A∪T')):
  bm G t (Q.card+k) (aK Q∪A∪T):=by
 rcases hc.eq_or_lt with he|he
 ·have hp:0< k:=Nat.pos_of_mul_pos_right (by omega:0< k*t)
  have h₀:=ih ∅ (Finset.empty_subset _) ht (k-1)
   (by rw [Finset.card_empty,Nat.sub_mul,one_mul]; omega)
  rw [Finset.union_empty] at h₀
  have hh:=h₀.add ht (gy (G.isNClique_iff.mpr ⟨hcl,he⟩)) hd
  rwa [add_assoc,Nat.sub_add_cancel hp] at hh
 exact ih _ (Finset.Subset.refl _) he k hs
lemma oE (ht:0< t) (fq:bG G B t Q)
  (hr:fJ G B Q t A.card)
  (hs:A⊆B) (hx:Disjoint (aK Q) A)
  (hu:T⊆B) (hcl:G.IsClique T) (hl:T.card< t)
  (hd:Disjoint (aK Q∪A) T)
  (hc:A.card+T.card=k*t):
  bm G t (Q.card+k) (aK Q∪A∪T):=by
 induction A using Finset.induction_on generalizing Q T k with
 | empty=>
  rw [Finset.card_empty] at hc
  have hk:k=0:=by
   by_contra! h
   have:=Nat.le_mul_of_pos_left t (Nat.pos_of_ne_zero h)
   omega
  subst k
  have he:=Finset.card_eq_zero.mp (show T.card=0 by omega)
  simpa [he] using fq.xX ht
 | @insert x A hxa ih=>
  rw [Finset.card_insert_of_notMem hxa] at hr hc
  obtain ⟨b,hb⟩:=Finset.card_pos.mp
   (lt_of_lt_of_le (Nat.succ_pos _) (hr x (hs (Finset.mem_insert_self _ _)) T hu hl))
  obtain ⟨hb,hf⟩:=Finset.mem_filter.mp hb
  obtain ⟨fq',hd',he⟩:=fq.take hb
  have hb':=fq.ready b hb
  have hc':=Finset.card_erase_add_one hb
  have ai:b.bd⊆aK Q:=Finset.subset_biUnion_of_mem _ hb
  have hs':aK (Q.erase b)⊆aK Q:=by
   exact Finset.subset_union_right.trans he.le
  have hdt:=Finset.disjoint_union_left.mp hd
  obtain ⟨h₁,h₂,h₃⟩:=aE.jg hb' hf hcl (hdt.1.symm.mono_right ai)
  have h₄:b.aV∈ b.bd:=Finset.mem_insert_self _ _
  have hdc:Disjoint (aK (Q.erase b)∪A) (insert b.aV T):=by
   apply Finset.disjoint_right.mpr
   intro y hy h
   rcases Finset.mem_insert.mp hy with rfl|hy
   ·exact (Finset.mem_union.mp h).elim (Finset.disjoint_left.mp hd' h₄)
     fun e=> Finset.disjoint_left.mp hx (ai h₄) (Finset.mem_insert_of_mem e)
   exact Finset.disjoint_right.mp hd hy
    ((Finset.union_subset_union hs' (Finset.subset_insert x A)) h)
  have t8:bm G t ((Q.erase b).card+k)
    (aK (Q.erase b)∪A∪insert b.aV T):=by
   refine pz ht (by omega) h₂ hdc (by omega) (fun T' ht' hl r he'=>?_)
   exact ih fq' (hr.erase b) ((Finset.subset_insert _ _).trans hs)
    (hx.mono hs' (Finset.subset_insert _ _))
    (ht'.trans (Finset.insert_subset (hb'.sub h₄) hu))
    (h₂.subset (fun _ hy=> ht' hy)) hl (hdc.mono_right ht') he'
  have tA:Disjoint (aK (Q.erase b)∪A∪insert b.aV T) (insert x b.a8):=by
   refine Finset.disjoint_right.mpr fun y hy h=>?_
   have h':=hb'.ev
   have hne:x∉aK Q:=Finset.disjoint_right.mp hx (Finset.mem_insert_self x A)
   rcases Finset.mem_insert.mp hy with rfl|hy
   ·simp only [Finset.mem_union,Finset.mem_insert] at h
    rcases h with (h|h)|(h|h)
    ·exact hne (hs' h)
    ·contradiction
    ·exact hne (h.symm ▸ ai h₄)
    exact Finset.disjoint_left.mp hdt.2 (Finset.mem_insert_self _ _) h
   have hy':y∈ b.bd:=Finset.mem_insert_of_mem hy
   simp only [Finset.mem_union,Finset.mem_insert] at h
   rcases h with (h|h)|(h|h)
   ·exact Finset.disjoint_left.mp hd' hy' h
   ·exact Finset.disjoint_left.mp hx (ai hy') (Finset.mem_insert_of_mem h)
   ·exact h' (h ▸ hy)
   exact Finset.disjoint_left.mp hdt.1 (ai hy') h
  have tG:=t8.add ht (gy h₁) tA
  have heq:aK (Q.erase b)∪A∪insert b.aV T∪insert x b.a8=
    aK Q∪insert x A∪T:=by
   rw [← he]
   ext
   simp only [Finset.mem_union,Finset.mem_insert,aE.bd]
   tauto
  rwa [heq,show (Q.erase b).card+k+1=Q.card+k by omega] at tG
end Kb
namespace Kb
variable {W:Type} {G:SimpleGraph W} [DecidableRel G.Adj]
 {U S T A B:Finset W} {m z r t k e R n N h:ℕ}
 {w:W→ℝ} {L M H D C a b:ℝ}
variable {Q:Finset (aE W)} {b':aE W} {D' F:Finset W} {x y:W}
lemma gL.ff [Fintype W] (ht:0< t) (hu:B.card=t*N)
  (s:gL G B t N e Q):bF G B t N:=by
 have hn:=s.small
 let U:=B \ aK Q
 have hm:U.card=t*(N-Q.card):=by
  rw [Finset.card_sdiff_of_subset s.fleet.subset,hu,s.fleet.size,Nat.mul_sub]
 obtain ⟨S,hs,k,hk,hl,he⟩:=oK (by omega:0< N-Q.card) ht hm
  (fun x hx=> s.degree x (Finset.mem_sdiff.mp hx).1)
 let A:=U \ S
 have ha:A.card=(N-Q.card-k)*t:=by
  rw [Finset.card_sdiff_of_subset hs,hm,hk.size,Nat.sub_mul,mul_comm t]
 have hac:A.card≤ t^2*e:=by
  rw [ha,mul_comm,sq,mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)
 have hab:A⊆U:=Finset.sdiff_subset
 have had:Disjoint (aK Q) U:=Finset.sdiff_disjoint.symm
 have tK:fJ G B Q t A.card:=
  fun v hv T hT ht'=> hac.trans (s.ready _ hv _ hT ht')
 have ng:=oE ht s.fleet tK (hab.trans Finset.sdiff_subset)
  (had.mono_right hab) (Finset.empty_subset B) (by simp) (by simpa)
  (by simp) (by simpa using ha:A.card+(∅:Finset W).card=(N-Q.card-k)*t)
 rw [Finset.union_empty] at ng
 have c1:=ng.add ht hk (Finset.disjoint_union_left.mpr
  ⟨had.mono_right hs,Finset.sdiff_disjoint⟩)
 rw [Finset.union_assoc,Finset.sdiff_union_of_subset hs,
  Finset.union_sdiff_of_subset s.fleet.subset,
  show Q.card+(N - Q.card - k)+k=N by omega] at c1
 exact c1.ff
lemma u3:gG:=by
 intro t Z ht hZ
 obtain ⟨C,hC⟩:=qg ht hZ
 refine ⟨C,?_⟩
 intro W _ G _ B N h z hh hi hz hc hd hr
 obtain ⟨Q,e,s⟩:=hC W G B N h z hh hi hz hc hd hr
 exact s.ff (by omega) hc
lemma few (d:ℕ) (hd:2≤ d):Few d:=
 qq u3 hd
end Kb
namespace Kb
structure a0 {V W:Type} (H:SimpleGraph V) (G:SimpleGraph W)
  (S:Finset V) (f:V→ W):Prop where
 inj:Set.InjOn f S
 adj:∀ x∈ S,∀ y∈ S,H.Adj x y→ G.Adj (f x) (f y)
variable {V W J:Type} {H:SimpleGraph V} {G:SimpleGraph W}
 {U S T A B C:Finset V} {Z X Y R:Finset W}
 {f g:V→ W} {x y z:V} {u v:W} {d n k m l K r:ℕ}
 {I:Finset J} {p:J→ℝ} {a:J→ W} {ρ γ μ:ℝ}
lemma a0.restrict (h:a0 H G S f) (ht:T⊆S)
  (he:∀ x∈ T,g x=f x):a0 H G T g:=by
 refine ⟨fun x hx y hy e=> h.inj (ht hx) (ht hy) ?_,fun x hx y hy ce=>?_⟩
 ·rwa [he x hx,he y hy] at e
 rw [he x hx,he y hy]
 exact h.adj _ (ht hx) _ (ht hy) ce
lemma a0.et (h:a0 H G S f)
  (hf:∀ y∈ S,g y=f y) (hu:g x∉S.image f)
  (ha:∀ y∈ S,H.Adj x y→ G.Adj (g x) (f y)):
  a0 H G (insert x S) g:=by
 refine ⟨?_,?_⟩
 ·intro y hy' z hz' he
  rcases Finset.mem_insert.mp hy' with rfl|hy<;>
   rcases Finset.mem_insert.mp hz' with rfl|hz
  ·rfl
  ·exact False.elim (hu (Finset.mem_image.mpr ⟨z,hz,(hf z hz).symm.trans he.symm⟩))
  ·exact False.elim (hu (Finset.mem_image.mpr ⟨y,hy,(hf y hy).symm.trans he⟩))
  rw [hf _ hy,hf _ hz] at he
  exact h.inj hy hz he
 intro y hy' z hz' he
 rcases Finset.mem_insert.mp hy' with rfl|hy<;>
  rcases Finset.mem_insert.mp hz' with rfl|hz
 ·exact (he.ne rfl).elim
 ·rw [hf _ hz]
  exact ha _ hz he
 ·rw [hf _ hy]
  exact (ha _ hy he.symm).symm
 rw [hf _ hy,hf _ hz]
 exact h.adj _ hy _ hz he
lemma a0.jg (h:a0 H G S f) (hx:x∉S) (hz:z∈ S)
  (hu:u∉S.image f) (hne:¬ H.Adj x z)
  (ha:∀ y∈ S,H.Adj x y→ G.Adj (f z) (f y))
  (hb:∀ y∈ S,H.Adj z y→ G.Adj u (f y)):
  ∃ g,a0 H G (insert x S) g∧∀ y∈ S,y≠z→ g y=f y:=by
 let g:=Function.update (Function.update f z u) x (f z)
 have he (y) (hy:y∈ S) (hne:y≠z):g y=f y:=by
  simp [g,show y≠x from fun e=> hx (e ▸ hy),hne]
 have gx:g x=f z:=by simp [g]
 have gz:g z=u:=by simp [g,show z≠x from fun e=> hx (e ▸ hz)]
 have hs:=Finset.erase_subset z S
 have h₀:=h.restrict hs (fun y hy=> he _ (hs hy) (Finset.mem_erase.mp hy).1)
 have h₁:a0 H G S g:=by
  rw [← Finset.insert_erase hz]
  refine h₀.et (fun _ _=> rfl) ?_ (fun y hy e=>?_)
  ·rw [gz]
   intro h'
   obtain ⟨y,hy,e⟩:=Finset.mem_image.mp h'
   rw [he _ (hs hy) (Finset.mem_erase.mp hy).1] at e
   exact hu (Finset.mem_image.mpr ⟨y,hs hy,e⟩)
  rw [gz,he _ (hs hy) (Finset.mem_erase.mp hy).1]
  exact hb _ (hs hy) e
 refine ⟨g,h₁.et (fun _ _=> rfl) ?_ ?_,he⟩
 ·rw [gx]
  intro h'
  obtain ⟨y,hy,e⟩:=Finset.mem_image.mp h'
  by_cases ey:y=z
  ·rw [ey,gz] at e
   exact hu (Finset.mem_image.mpr ⟨z,hz,e.symm⟩)
  rw [he _ hy ey] at e
  exact ey (h.inj hy hz e)
 intro y hy e
 rw [gx,he _ hy (fun eq=> hne (eq ▸ e))]
 exact ha y hy e
end Kb
namespace Kb
def dM {V W:Type} (H:SimpleGraph V) (G:SimpleGraph W)
  (f:V→ W) (z:V) (i:W×Finset W):Prop:=
 (∀y∈ i.2,G.Adj (f z) y)∧∀ y,H.Adj z y→ G.Adj i.1 (f y)
structure cU {V W:Type} (H:SimpleGraph V) (G:SimpleGraph W)
  (S C:Finset V) (f:V→ W) (d k:ℕ):Prop where
 sub:C⊆S
 fixed:∀ z∈ C,∀ y,H.Adj z y→ y∈ S
 stable:∀ x∈ C,∀ y∈ C,¬ H.Adj x y
 enough:∀ v (T:Finset W),T.card≤ d→ k≤(C.filter fun z=> dM H G f z (v,T)).card
variable {V W J:Type} {H:SimpleGraph V} {G:SimpleGraph W}
 {U S T A B C:Finset V} {Z X Y R:Finset W}
 {f g:V→ W} {x y z:V} {u v:W} {d n k m l K r:ℕ}
 {I:Finset J} {p:J→ℝ} {a:J→ W} {ρ γ μ:ℝ}
lemma dM.congr (h:dM H G f z (v,X)) (hz:g z=f z)
  (he:∀ y,H.Adj z y→ g y=f y):dM H G g z (v,X):=
 ⟨by rw [hz]; exact h.1,fun y hy=> by rw [he y hy]; exact h.2 y hy⟩
lemma cU.extend (r:cU H G S C f d k) (hs:S⊆T)
  (he:∀ y∈ S,g y=f y):cU H G T C g d k:=by
 refine ⟨r.sub.trans hs,fun z hz y hy=> hs (r.fixed _ hz _ hy),r.stable,fun v A ha=>
  (r.enough v A ha).trans (Finset.card_le_card ?_)⟩
 intro z hz
 obtain ⟨hz,h⟩:=Finset.mem_filter.mp hz
 exact Finset.mem_filter.mpr ⟨hz,h.congr (he _ (r.sub hz)) (fun _ hy=> he _ (r.fixed _ hz _ hy))⟩
lemma cU.pJ (r:cU H G S C f d (k+1))
  (hz:z∈ C) (he:∀ y∈ S,y≠z→ g y=f y):
  cU H G (insert x S) (C.erase z) g d k:=by
 have hs:=Finset.erase_subset z C
 refine ⟨(hs.trans r.sub).trans (Finset.subset_insert _ _),
  fun b hb y hy=> Finset.mem_insert_of_mem (r.fixed _ (hs hb) _ hy),
  fun a ha b hb=> r.stable _ (hs ha) _ (hs hb),fun v A ha=>?_⟩
 let E:=C.filter fun y=> dM H G f y (v,A)
 have hm:k+1≤ E.card:=r.enough v _ ha
 refine le_trans (show k≤(E.erase z).card by
  by_cases h:z∈ E
  ·have:=Finset.card_erase_add_one h; omega
  rw [Finset.erase_eq_of_notMem h]; omega) (Finset.card_le_card ?_)
 intro y hy
 obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hy
 obtain ⟨hy,h⟩:=Finset.mem_filter.mp hm
 exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne,hy⟩,
  h.congr (he _ (r.sub hy) hne) fun w hw=> he _ (r.fixed y hy _ hw)
   (fun e=> r.stable _ hy _ hz (e ▸ hw))⟩
lemma cU.eo [Fintype V] [Fintype W] [DecidableRel H.Adj]
  (r:cU H G S C f d k) (h:a0 H G S f) (hd:H.maxDegree≤ d)
  (hn:Fintype.card V≤ Fintype.card W) (hk:Fintype.card V≤ S.card+k):
  fK G H:=by
 induction k generalizing S C f
 all_goals
  by_cases c1:S=Finset.univ
  ·subst S
   exact ⟨f,fun _ _ e=> h.inj (Finset.mem_univ _) (Finset.mem_univ _) e,
    fun _ _=> h.adj _ (Finset.mem_univ _) _ (Finset.mem_univ _)⟩
  have hl:=Finset.card_lt_card (Finset.ssubset_univ_iff.mpr c1)
  rw [Finset.card_univ] at hl
 ·omega
 ·rename_i k ih
  obtain ⟨x,hx⟩:=Finset.exists_mem_notMem_of_card_lt_card
   (show S.card<(Finset.univ:Finset V).card by simpa using hl)
  obtain ⟨u,_,hu⟩:=Finset.exists_mem_notMem_of_card_lt_card
   (show (S.image f).card<(Finset.univ:Finset W).card by
    rw [Finset.card_univ]; exact Finset.card_image_le.trans_lt (hl.trans_le hn))
  let A:=(H.neighborFinset x∩S).image f
  have ha:A.card≤ d:=Finset.card_image_le.trans
   ((Finset.card_le_card Finset.inter_subset_left).trans ((H.degree_le_maxDegree x).trans hd))
  obtain ⟨z,hz⟩:=Finset.card_pos.mp ((Nat.succ_pos _).trans_le (r.enough u _ ha))
  obtain ⟨hz,nc⟩:=Finset.mem_filter.mp hz
  obtain ⟨g,hg,he⟩:=h.jg hx.2 (r.sub hz) hu
   (fun e=> hx.2 (r.fixed _ hz _ e.symm))
   (fun y hy e=> nc.1 (f y) (Finset.mem_image.mpr ⟨y,Finset.mem_inter.mpr
    ⟨(H.mem_neighborFinset _ _).mpr e,hy⟩,rfl⟩)) (fun y _=> nc.2 y)
  exact ih (r.pJ hz he) hg (by rw [Finset.card_insert_of_notMem hx.2]; omega)
end Kb
namespace Kb
variable {V W J:Type} {H:SimpleGraph V} {G:SimpleGraph W}
 {U S T A B C:Finset V} {Z X Y R:Finset W}
 {f g:V→ W} {x y z:V} {u v:W} {d n k m l K r:ℕ}
 {I:Finset J} {p:J→ℝ} {a:J→ W} {ρ γ μ:ℝ}
variable [Fintype V] [DecidableRel H.Adj]
def ao (H:SimpleGraph V) [DecidableRel H.Adj] (S:Finset V):ℕ→ Finset V
 | 0=> S
 | r+1=>(ao H S r).biUnion (am.aL H)
lemma d2:x∈ ao H S (r+1)↔∃ y∈ ao H S r,x=y∨H.Adj y x:=by
 simp only [ao,Finset.mem_biUnion,am.bz]
lemma cP (h:x∈ ao H S r):x∈ ao H S (r+1):=
 d2.mpr ⟨x,h,Or.inl rfl⟩
lemma fD (h:x∈ ao H S r) (e:H.Adj x y):y∈ ao H S (r+1):=
 d2.mpr ⟨x,h,Or.inr e⟩
lemma kC (h:r≤ k):ao H S r⊆ao H S k:=by
 induction h with
 | refl=> exact Finset.Subset.refl _
 | step _ ih=> exact fun _ hx=> cP (ih hx)
lemma fE (h:H.maxDegree≤ d) (S:Finset V) (r:ℕ):
  (ao H S r).card≤ S.card*(d+1)^r:=by
 induction r with
 | zero=> simp [ao]
 | succ r ih=>
  rw [ao,pow_succ,← mul_assoc]
  apply Finset.card_biUnion_le.trans
  exact (Finset.sum_le_sum (fun x (_:x∈ ao H S r)=>
   show (am.aL H x).card≤ d+1 by rw [am.la]; exact Nat.succ_le_succ ((H.degree_le_maxDegree _).trans h))).trans
   (by rw [Finset.sum_const,smul_eq_mul];exact Nat.mul_le_mul_right _ ih)
lemma kK (hx:x∉ao H S 2) (hy:y∈ am.aL H x):
  y∉S∧∀ z∈ S,¬ H.Adj y z:=by
 have h₁:y∉ao H S 1:=fun h=> hx (d2.mpr
  ⟨y,h,am.bz.mp (am.ov.mp hy)⟩)
 exact ⟨fun h=> h₁ (cP (r:=0) h),fun z hz e=>
  h₁ (fD (r:=0) hz e.symm)⟩
lemma qC (hd:H.maxDegree≤ d) (hx:x∈ aC d H)
  (hu:U⊆H.neighborFinset x) (hs:U.Nonempty):
  ∃ y∈ U,((H.neighborFinset y)∩U.erase y).card+2≤ d:=by
 have hn:=(Finset.card_le_card hu).trans ((H.degree_le_maxDegree x).trans hd)
 have he:∃ y∈ U,(U.card=d→∃ z∈ U,y≠z∧¬ H.Adj y z):=by
  by_cases h:U.card=d
  ·have h₀:=Finset.eq_of_subset_of_card_le hu
    ((H.degree_le_maxDegree x).trans (hd.trans h.ge))
   subst U
   rcases lF hd hx with h₁|⟨y,z,hy,hz,hne,h₁⟩
   ·rw [H.card_neighborFinset_eq_degree] at h; omega
   exact ⟨y,(H.mem_neighborFinset _ _).mpr hy,fun _=>
    ⟨z,(H.mem_neighborFinset _ _).mpr hz,hne,h₁⟩⟩
  obtain ⟨y,hy⟩:=hs
  exact ⟨y,hy,fun e=>(h e).elim⟩
 obtain ⟨y,hy,he⟩:=he
 refine ⟨y,hy,?_⟩
 have hs':H.neighborFinset y∩U.erase y⊆U.erase y:=Finset.inter_subset_right
 have hc:=Finset.card_erase_add_one hy
 rcases hn.eq_or_lt with h|h
 ·obtain ⟨z,hz,hne,hz'⟩:=he h
  have hlt:=Finset.card_lt_card (show H.neighborFinset y∩U.erase y ⊂ U.erase y from
   ⟨hs',fun t9=> hz' ((H.mem_neighborFinset _ _).mp
    (Finset.mem_inter.mp (t9 (Finset.mem_erase.mpr ⟨hne.symm,hz⟩))).1)⟩)
  omega
 have:=Finset.card_le_card hs'
 omega
end Kb
namespace Kb
structure eg {W:Type} [Fintype W] (G:SimpleGraph W) (d L l K:ℕ):Prop where
 many:0< l
 aO:Fintype.card W≤ K*l
 ground:l≤ Fintype.card W
 common:∀ Z:Finset W,Z.card≤ L→∀ T:Finset W,T.card≤ d→
  l≤(aM G T (Finset.univ \ Z)).card
variable {V W J:Type} {H:SimpleGraph V} {G:SimpleGraph W}
 {U S T A B C:Finset V} {Z X Y R:Finset W}
 {f g:V→ W} {x y z:V} {u v:W} {d n k m l K r:ℕ}
 {I:Finset J} {p:J→ℝ} {a:J→ W} {ρ γ μ:ℝ}
variable [Fintype W] {L:ℕ} {R':J→ Finset W}
lemma eg.choose (h:eg G d L l K) (hz:Z.card≤ L)
  (hp:∀ j∈ I,0≤ p j) (hh:∀ j∈ I,(R' j).card≤ d):
  ∃ w∉Z,∃ T⊆I,(∀j∈ T,∀ v∈ R' j,G.Adj w v)∧
   ∑ j∈ I,p j≤(K:ℝ)*∑j∈ T,p j:=by
 obtain ⟨w,hw,T,ht,hx,he⟩:=fH
  (Finset.card_pos.mp (h.many.trans_le ((h.common Z hz ∅ (by simp)).trans
   (Finset.card_le_card (fun _ h'=>(aT.mp h').1))))) h.many
  ((Finset.card_le_univ _).trans h.aO) hp (fun j=> aM G (R' j) (Finset.univ \ Z))
  (fun _ _=> fun _ h'=>(aT.mp h').1) (fun j hj=> h.common Z hz _ (hh j hj))
 exact ⟨w,(Finset.mem_sdiff.mp hw).2,T,ht,fun j hj=>(aT.mp (hx j hj)).2,he⟩
lemma xE [DecidableRel G.Adj] (hl:0< l) (hk:Fintype.card W≤ K*l)
  (hn:L+d*m+l≤ Fintype.card W) (hm:∀ w S,ae G w S≤ m):
  eg G d L l K:=by
 refine ⟨hl,hk,by omega,fun Z hz T ht=>?_⟩
 have hc:=cz G (U:=T) (S:=Finset.univ \ Z)
  (fun x _=> hm x _)
 rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ] at hc
 have:=Nat.mul_le_mul_right m ht
 omega
omit [Fintype W] in
lemma a0.put (h:a0 H G S f) (hx:x∉S)
  (hu:u∉S.image f) (ha:∀ y∈ S,H.Adj x y→ G.Adj u (f y)):
  ∃ g,a0 H G (insert x S) g∧g x=u∧∀ y∈ S,g y=f y:=by
 let g:=Function.update f x u
 have hx':g x=u:=by simp [g]
 have he (y) (hy:y∈ S):g y=f y:=by
  simp [g,show y≠x from fun h=> hx (h ▸ hy)]
 exact ⟨g,h.et he (hx'.symm ▸ hu) (by rw [hx'];exact ha),hx',he⟩
end Kb
namespace Kb
variable {V W J:Type} {H:SimpleGraph V} {G:SimpleGraph W}
 {U S T A B C:Finset V} {Z X Y R:Finset W}
 {f g:V→ W} {x y z:V} {u v:W} {d n k m l K r:ℕ}
 {I:Finset J} {p:J→ℝ} {a:J→ W} {ρ γ μ:ℝ}
variable [Fintype V] [DecidableRel H.Adj]
variable [Fintype W] {L:ℕ} {R':J→ Finset W}
lemma yf (hd:H.maxDegree≤ d) (hx:x∈ aC d H)
  (hf:x∉ao H S 2) (hs:a0 H G S f) (hg:eg G d L l K)
  (hb:S.card+d+1≤ L) (hp:∀ j∈ I,0≤ p j)
  (hh:∀ j∈ I,(R' j).card≤ d)
  (hu:U⊆H.neighborFinset x):
  ∃ g,a0 H G (insert x (U∪S)) g∧(∀y∈ S,g y=f y)∧
   ∃ J'⊆I,(∀j∈ J',(∀w∈ R' j,G.Adj (g x) w)∧
    ∀ y∈ U,G.Adj (a j) (g y))∧
    ∑ j∈ I,p j≤(K:ℝ)^(U.card+1)*∑j∈ J',p j:=by
 induction U using Finset.strongInductionOn with
 | _ U ih=>
  rcases U.eq_empty_or_nonempty with rfl|hne
  ·have sep:=kK hf (am.bz.mpr (Or.inl rfl))
   obtain ⟨w,hw,J',hJ,hw',he⟩:=hg.choose (Z:=S.image f)
    (Finset.card_image_le.trans (by omega)) hp hh
   obtain ⟨g,hg,hx',hg'⟩:=hs.put sep.1 hw (fun y hy e=>(sep.2 _ hy e).elim)
   rw [Finset.empty_union,Finset.card_empty,zero_add,pow_one]
   exact ⟨g,hg,hg',J',hJ,fun j hj=>⟨by rw [hx'];exact hw' _ hj,by simp⟩,he⟩
  obtain ⟨y,hy,ht⟩:=qC hd hx hu hne
  obtain ⟨g,hg',he,J',hJ,hf',hc⟩:=ih _ (Finset.erase_ssubset hy)
   ((Finset.erase_subset _ _).trans hu)
  let A:=insert x (U.erase y∪S)
  let Y:=H.neighborFinset y∩U.erase y
  have hyx:=(H.mem_neighborFinset _ _).mp (hu hy)
  have sep:=kK hf (am.bz.mpr (Or.inr hyx))
  have hya:y∉A:=by simp [A,hyx.ne.symm,sep.1]
  have hsz:(A.image g).card≤ L:=by
   have h₁:=(Finset.card_le_card hu).trans ((H.degree_le_maxDegree x).trans hd)
   have h₂:=Finset.card_erase_add_one hy
   apply Finset.card_image_le.trans
   exact (Finset.card_insert_le _ _).trans (Nat.succ_le_of_lt (lt_of_le_of_lt
    (Finset.card_union_le _ _) (by omega)))
  let M:=insert (g x) (Y.image g)
  have hmc:M.card+1≤ d:=(Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
   (Nat.succ_le_succ (Finset.card_image_le (s:=Y) (f:=g))))).trans ht
  let D:=Finset.univ \ A.image g
  let M' j:=insert (a j) M
  have hcm (j):l≤(aM G (M' j) D).card:=
   hg.common _ hsz _ ((Finset.card_insert_le _ _).trans hmc)
  obtain ⟨w,hw,J'',hJ',hw',hc'⟩:=fH
   (Finset.card_pos.mp (hg.many.trans_le (hg.common _ hsz M (by omega)))) hg.many
   ((Finset.card_le_univ _).trans hg.aO)
   (fun j hj=> hp j (hJ hj)) (fun j=> aM G (M' j) D)
   (fun j _ v hv=> aT.mpr ⟨(aT.mp hv).1,fun u hu=>
    (aT.mp hv).2 u (Finset.mem_insert_of_mem hu)⟩) (fun j _=> hcm j)
  obtain ⟨hw,had⟩:=aT.mp hw
  have hwg (v) (hv:v∈ A) (e:H.Adj y v):G.Adj w (g v):=by
   rcases Finset.mem_insert.mp hv with rfl|hv
   ·exact had _ (Finset.mem_insert_self _ _)
   rcases Finset.mem_union.mp hv with hv|hv
   ·exact had _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v,
     Finset.mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr e,hv⟩,rfl⟩))
   exact (sep.2 _ hv e).elim
  obtain ⟨g',h7,uz,he'⟩:=hg'.put hya (Finset.mem_sdiff.mp hw).2 hwg
  have heq:insert y A=insert x (U∪S):=by
   rw [show insert y A=insert x (insert y (U.erase y∪S)) from Finset.insert_comm _ _ _,
    ← Finset.insert_union,Finset.insert_erase hy]
  rw [heq] at h7
  refine ⟨g',h7,fun v hv=>(he' _ (Finset.mem_insert_of_mem
   (Finset.mem_union_right _ hv))).trans (he _ hv),J'',hJ'.trans hJ,fun j hj=>?_,?_⟩
  obtain ⟨hc₀,hc₁⟩:=hf' j (hJ' hj)
  refine ⟨by rw [he' _ (Finset.mem_insert_self _ _)];exact hc₀,fun v hv=>?_⟩
  by_cases hev:v=y
  ·rw [hev,uz]
   exact ((aT.mp (hw' j hj)).2 _ (Finset.mem_insert_self _ _)).symm
  have hve:=Finset.mem_erase.mpr ⟨hev,hv⟩
  rw [he' _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ hve))]
  exact hc₁ _ hve
  apply hc.trans
  rw [Finset.card_erase_add_one hy,pow_succ,mul_assoc]
  exact mul_le_mul_of_nonneg_left hc' (by positivity)
end Kb
namespace Kb
structure dn {V W:Type} (H:SimpleGraph V) (G:SimpleGraph W)
  (d:ℕ) (Q:Finset (V×(V→ W))) (S:Finset V) (f:V→ W):Prop where
 placed:a0 H G S f
 small:S.card≤(d+1)*Q.card
 different:Set.InjOn Prod.fst (Q:Set (V×(V→ W)))
 recorded:∀ b∈ Q,∀ y,y=b.1∨H.Adj b.1 y→ y∈ S∧f y=b.2 y
 stable:∀ b∈ Q,∀ c∈ Q,¬ H.Adj b.1 c.1
def ek {V W:Type} (H:SimpleGraph V) (G:SimpleGraph W)
  (b:V×(V→ W)) (i:W×Finset W):ℝ:=
 if dM H G b.2 b.1 i then 1 else 0
variable {V W J:Type} {H:SimpleGraph V} {G:SimpleGraph W}
 {U S T A B C:Finset V} {Z X Y R:Finset W}
 {f g:V→ W} {x y z:V} {u v:W} {d n k m l K r:ℕ}
 {I:Finset J} {p:J→ℝ} {a:J→ W} {ρ γ μ:ℝ}
variable {Q:Finset (V×(V→ W))} {b:V×(V→ W)}
lemma dn.aV (h:dn H G d Q S f) (hb:b∈ Q):b.1∈ S:=
 (h.recorded b hb _ (Or.inl rfl)).1
lemma dn.et [Fintype V] [DecidableRel H.Adj] (h:dn H G d Q S f)
  (hd:H.maxDegree≤ d) (hx:x∉ao H S 2) (he:∀ y∈ S,g y=f y)
  (hp:a0 H G (insert x (H.neighborFinset x∪S)) g):
  (x,g)∉Q∧dn H G d (insert (x,g) Q) (insert x (H.neighborFinset x∪S)) g:=by
 obtain ⟨hxn,hxf⟩:=kK hx (am.bz.mpr (Or.inl rfl))
 have h₀:(x,g)∉Q:=fun hb=> hxn (h.aV hb)
 refine ⟨h₀,hp,?_,?_,?_,?_⟩
 ·rw [Finset.card_insert_of_notMem h₀,mul_add,mul_one]
  apply (Finset.card_insert_le _ _).trans
  have:=h.small
  have hn:=Finset.card_union_le (H.neighborFinset x) S
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hn
  have:=(H.degree_le_maxDegree x).trans hd
  omega
 ·intro b hb c hc e
  rcases Finset.mem_insert.mp hb with rfl|hb<;>
   rcases Finset.mem_insert.mp hc with rfl|hc
  ·rfl
  ·change x=c.1 at e
   exact False.elim (hxn (e.symm ▸ h.aV hc))
  ·change b.1=x at e
   exact False.elim (hxn (e ▸ h.aV hb))
  exact h.different hb hc e
 ·intro b hb y hy
  rcases Finset.mem_insert.mp hb with rfl|hb
  ·exact ⟨Finset.mem_insert.mpr (hy.imp_right (fun e=> Finset.mem_union_left _
    ((H.mem_neighborFinset _ _).mpr e))),rfl⟩
  obtain ⟨hy,hy'⟩:=h.recorded _ hb _ hy
  exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ hy),(he y hy).trans hy'⟩
 intro b hb c hc
 rcases Finset.mem_insert.mp hb with rfl|hb<;>
  rcases Finset.mem_insert.mp hc with rfl|hc
 ·exact fun e=> e.ne rfl
 ·exact hxf _ (h.aV hc)
 ·exact fun e=> hxf _ (h.aV hb) e.symm
 exact h.stable _ hb _ hc
lemma dn.eX [Fintype W] (h:dn H G d Q S f)
  (hh:∀ i∈ cQ (Finset.univ:Finset W) (d+1),
   (k:ℝ)≤∑ b∈ Q,ek H G b i):
  cU H G S (Q.image Prod.fst) f d k:=by
 refine ⟨?_,?_,?_,fun v T ht=>?_⟩
 ·intro y hy
  obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hy
  exact h.aV hb
 ·intro y hy z e
  obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hy
  exact (h.recorded b hb _ (Or.inr e)).1
 ·intro y hy z hz
  obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hy
  obtain ⟨c,hc,rfl⟩:=Finset.mem_image.mp hz
  exact h.stable _ hb _ hc
 have hm:=hh (v,T) (fz.mpr
  ⟨Finset.mem_univ _,Finset.subset_univ _,Nat.lt_succ_of_le ht⟩)
 unfold ek at hm
 rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at hm
 let B:=Q.filter fun b=> dM H G b.2 b.1 (v,T)
 have he:k≤ B.card:=by exact_mod_cast hm
 have hi:Set.InjOn Prod.fst (B:Set (V×(V→ W))):=
  fun _ hb _ hc=> h.different (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hc).1
 rw [← Finset.card_image_of_injOn hi] at he
 refine he.trans (Finset.card_le_card (fun y hy=>?_))
 obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hy
 obtain ⟨hb,hc⟩:=Finset.mem_filter.mp hb
 exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hb,hc.congr
  (h.recorded b hb _ (Or.inl rfl)).2 fun z hz=>(h.recorded b hb _ (Or.inr hz)).2⟩
end Kb
namespace Kb
variable {V W J:Type} {H:SimpleGraph V} {G:SimpleGraph W}
 {U S T A B C:Finset V} {Z X Y R:Finset W}
 {f g:V→ W} {x y z:V} {u v:W} {d n k m l K r:ℕ}
 {I:Finset J} {p:J→ℝ} {a:J→ W} {ρ γ μ:ℝ}
variable [Fintype V] [DecidableRel H.Adj]
variable [Fintype W] {L:ℕ} {R':J→ Finset W}
lemma w6 (hd:H.maxDegree≤ d)
  (hf:(d+1)*r*(d+1)^2<(aC d H).card)
  (hg:eg G d ((d+1)*r) l K) (hk:1≤ K)
  (hρ:0<ρ) (hu:4*ρ≤1) (hγ:(K:ℝ)^(d+1)*(4*ρ)≤1):
  ec.e5 (fun Q=>∃ S f,dn H G d Q S f) r (cQ Finset.univ (d+1))
   (fun _=>4*ρ) (ek H G) ρ 2:=by
 intro Q hQ hr p hp
 obtain ⟨S,f,h⟩:=hQ
 have hq:=h.small.trans (Nat.mul_le_mul_left _ hr.le)
 have hs:=(fE hd S 2).trans_lt ((Nat.mul_le_mul_right _ hq).trans_lt hf)
 obtain ⟨x,hx,hf'⟩:=Finset.exists_mem_notMem_of_card_lt_card hs
 have hb:=h.small
 have hc:=Nat.mul_le_mul_left (d+1) hr
 rw [Nat.mul_succ] at hc
 obtain ⟨g,hg',he,I,hI,hc',hw⟩:=yf (a:=Prod.fst) (R':=Prod.snd)
  hd hx hf' h.placed hg (by omega) hp (fun _ hi=>
   Nat.le_of_lt_succ (fz.mp hi).2.2) (Finset.Subset.refl _)
 obtain ⟨he',hh⟩:=h.et hd hf' he hg'
 refine ⟨(x,g),he',⟨insert x (H.neighborFinset x∪S),g,by convert hh using 1;ext; simp⟩,?_,?_⟩
 ·intro i _
  unfold ek
  split<;> rw [abs_le]<;> constructor<;> linarith
 have hb':(K:ℝ)^((H.neighborFinset x).card+1)*(4*ρ)≤1:=
  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast hk)
   (Nat.succ_le_succ ((H.degree_le_maxDegree x).trans hd))) (by positivity)).trans hγ
 have hI':∑ i∈ I,p i≤∑ i∈ cQ Finset.univ (d+1),p i*ek H G (x,g) i:=by
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hI
   (fun j hj _=> mul_nonneg (hp j hj) (by unfold ek;split<;> simp)))
  refine le_of_eq (Finset.sum_congr rfl (fun j hj=>?_))
  have hm:dM H G g x j:=⟨(hc' j hj).1,
   fun y hy=>(hc' j hj).2 y ((H.mem_neighborFinset _ _).mpr hy)⟩
  simp [ek,hm]
 rw [← Finset.sum_mul]
 apply le_trans _ hI'
 apply (mul_le_mul_of_nonneg_right hw (by positivity:0≤4*ρ)).trans
 rw [mul_right_comm]
 exact mul_le_of_le_one_left (Finset.sum_nonneg fun j hj=> hp j (hI hj)) hb'
lemma w7 (hd:H.maxDegree≤ d)
  (hf:(d+1)*r*(d+1)^2<(aC d H).card)
  (hg:eg G d ((d+1)*r) l K) (hk:1≤ K)
  (hρ:0<ρ) (hu:4*ρ≤1) (hγ:(K:ℝ)^(d+1)*(4*ρ)≤1)
  (hc:((cQ (Finset.univ:Finset W) (d+1)).card:ℝ)≤ Real.exp (ρ/2^2*(r*ρ)))
  (hh:(k:ℝ)≤ r*(2*ρ)):
  ∃ S C f,a0 H G S f∧S.card≤(d+1)*r∧cU H G S C f d k:=by
 have:Nonempty W:=Fintype.card_pos_iff.mp (hg.many.trans_le hg.ground)
 have h:=w6 hd hf hg hk hρ hu hγ
 have h₀:dn H G d ∅ ∅ (fun _=> Classical.arbitrary W):=by
  exact ⟨⟨by simp,by simp⟩,by simp,by simp,by simp,by simp⟩
 obtain ⟨Q,⟨S,f,hQ⟩,he,hb⟩:=h.oi ⟨_,_,h₀⟩ hρ (by linarith) hc
 refine ⟨S,_,f,hQ.placed,by rw [← he]; exact hQ.small,hQ.eX ?_⟩
 intro i hi
 exact hh.trans (by simpa [show 4*ρ - 2*ρ=2*ρ by ring] using hb i hi)
end Kb
namespace Kb
variable {V W J:Type} {H:SimpleGraph V} {G:SimpleGraph W}
 {U S T A B C:Finset V} {Z X Y R:Finset W}
 {f g:V→ W} {x y z:V} {u v:W} {d n k m l K r:ℕ}
 {I:Finset J} {p:J→ℝ} {a:J→ W} {ρ γ μ:ℝ}
variable [Fintype V] [DecidableRel H.Adj]
variable [Fintype W] {L:ℕ} {R':J→ Finset W}
def cF (d:ℕ):=4*(2*(4*(d+1)))^(d+1)
lemma bU.xD [DecidableRel G.Adj] (hn:4*(d+1)≤ Fintype.card W)
  (hd:bU d (Fintype.card W) G)
  (hb:4*(d+1)*L≤ Fintype.card W):
  eg G d L (Fintype.card W/(4*(d+1))) (2*(4*(d+1))):=by
 let n:=Fintype.card W
 let m:=(n+1)/(d+1)
 let l:=n/(4*(d+1))
 have hl:4*(d+1)*l≤ n:=Nat.mul_div_le _ _
 have hm:(d+1)*m≤ n+1:=Nat.mul_div_le _ _
 apply xE (Nat.div_pos hn (by positivity))
  (fc (by omega) hn) _ (hd.b1 rfl)
 change L+d*m+l≤ n
 apply Nat.le_of_mul_le_mul_left _ (show 0< d+1 by omega)
 have h':=Nat.mul_le_mul_left d hm
 rw [mul_add d,mul_one] at h'
 rw [mul_add,mul_add,mul_left_comm (d+1) d m,add_mul (a:=d) (b:=1) (c:=n),one_mul]
 rw [mul_assoc] at hl hb
 change 4*(d+1)≤ n at hn
 change 4*((d+1)*L)≤ n at hb
 omega
lemma u7 (d:ℕ):
  let K:=2*(4*(d+1))
  let ρ:=1/(cF d:ℝ)
  0<ρ∧4*ρ≤1∧(K:ℝ)^(d+1)*(4*ρ)≤1:=by
 intro K ρ
 have h₀:1≤ K:=by unfold K;omega
 have h₁:1≤(K:ℝ)^(d+1):=one_le_pow₀ (by exact_mod_cast h₀)
 have he:(cF d:ℝ)=4*(K:ℝ)^(d+1):=by
  change ((4*K^(d+1):ℕ):ℝ)=_
  push_cast
  rfl
 unfold ρ
 rw [he]
 refine ⟨by positivity,?_,?_⟩
 ·rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith
 rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
 linarith
lemma w8 (d Z M:ℕ):
  ∃ R A n₀:ℕ,0< A∧∀ n≥ n₀,∀ F:ℕ,n≤ Z*F→
   let r:=n/R
   let ρ:=1/(cF d:ℝ)
   4*(d+1)≤ n∧4*(d+1)*((d+1)*r)≤ n∧M*((d+1)*r)≤ n∧
   (d+1)*r*(d+1)^2< F∧n≤ A*(r/cF d)∧
   ((n+n*(n+1)^(d+1):ℕ):ℝ)≤ Real.exp (ρ/2^2*(r*ρ)):=by
 let E:=cF d
 have he:0< E:=by unfold E cF;positivity
 let ρ:=1/(E:ℝ)
 have hρ:0<ρ:=by unfold ρ;positivity
 let R:=1+4*(d+1)*(d+1)+M*(d+1)+Z*((d+1)*(d+1)^2)
 have hr:0< R:=by unfold R;positivity
 obtain ⟨N,hN⟩:=ec.n1 (d+1) (2*R) (by positivity:0<ρ/2^2*ρ)
 refine ⟨R,2*R*(2*E),4*(d+1)+R*(N+E),by positivity,?_⟩
 intro n hn F hF r ρ'
 have hr₀:N+E≤ r:=(Nat.le_div_iff_mul_le hr).mpr (by rw [mul_comm];omega)
 have hr₁:=Nat.mul_div_le n R
 change R*r≤ n at hr₁
 have h₂:=fc hr (show R≤ n by have:=Nat.le_mul_of_pos_right R (show 0< N+E by omega);omega)
 change n≤2*R*r at h₂
 refine ⟨by omega,?_,?_,?_,?_,?_⟩
 ·rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (show 4*(d+1)*(d+1)≤ R by unfold R;omega)).trans hr₁
 ·rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (show M*(d+1)≤ R by unfold R;omega)).trans hr₁
 ·apply lt_of_not_ge
  intro h
  have hh:=(hF.trans (Nat.mul_le_mul_left _ h))
  rw [mul_right_comm (d+1) r,← mul_assoc] at hh
  have hlt:=Nat.mul_lt_mul_of_pos_right
   (show Z*((d+1)*(d+1)^2)< R by unfold R;omega) (show 0< r by omega)
  omega
 ·rw [mul_assoc (2*R)]
  exact h₂.trans (Nat.mul_le_mul_left _ (fc he (by omega)))
 have hh:=hN r (by omega) n h₂
 rw [mul_right_comm,mul_assoc] at hh
 exact hh
end Kb
namespace Kb
def kZ (d Z:ℕ):Prop:=
 ∃ M:ℕ,∀ A:ℕ,0< A→∃ n₀:ℕ,∀ n≥ n₀,
  ∀ (V W:Type) [Fintype V] [Fintype W],
   Fintype.card V=n→ Fintype.card W=n→
  ∀ (H:SimpleGraph V) (G:SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj],
   H.maxDegree≤ d→ bU d n G→ n≤ Z*(aC d H).card→
  ∀ (S:Finset V) (f:V→ W),a0 H G S f→ M*S.card≤ n→
   ∃ T:Finset V,S⊆T∧∃ g,a0 H G T g∧(∀x∈ S,g x=f x)∧
    A*(n-T.card)≤ n
variable {V W J:Type} {H:SimpleGraph V} {G:SimpleGraph W}
 {U S T A B C:Finset V} {Z X Y R:Finset W}
 {f g:V→ W} {x y z:V} {u v:W} {d n k m l K r:ℕ}
 {I:Finset J} {p:J→ℝ} {a:J→ W} {ρ γ μ:ℝ}
variable [Fintype V] [DecidableRel H.Adj]
variable [Fintype W] {L:ℕ} {R':J→ Finset W}
lemma wD (d Z M:ℕ):
  ∃ A n₀:ℕ,0< A∧∀ n≥ n₀,
  ∀ (V W:Type) [Fintype V] [Fintype W],
   Fintype.card W=n→
  ∀ (H:SimpleGraph V) (G:SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj],
   H.maxDegree≤ d→ bU d n G→ n≤ Z*(aC d H).card→
  ∃ S C f k,a0 H G S f∧M*S.card≤ n∧n≤ A*k∧cU H G S C f d k:=by
 obtain ⟨R,A,n₀,hA,hh⟩:=w8 d Z M
 refine ⟨A,n₀,hA,?_⟩
 intro n hn V W _ _ hw H G _ _ hd hg hf
 subst n
 let n:=Fintype.card W
 let r:=n/R
 let ρ:=1/(cF d:ℝ)
 obtain ⟨hn',hl,hm,hf',ha,hc⟩:=hh _ hn _ hf
 obtain ⟨hρ,hu,hγ⟩:=u7 d
 have h₀:(cQ (Finset.univ:Finset W) (d+1)).card≤ n+n*(n+1)^(d+1):=by
  have h:=lf (Finset.univ:Finset W) (d+1)
  rw [cX,Finset.card_disjSum,Finset.card_univ] at h
  exact (Nat.le_add_left _ _).trans h
 have he:((r/cF d:ℕ):ℝ)≤ r*(2*ρ):=by
  have hh:=Nat.div_mul_le_self r (cF d)
  have hp:0< cF d:=by unfold cF;positivity
  have ht:((r/cF d:ℕ):ℝ)≤ r*ρ:=by
   unfold ρ
   rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
   exact_mod_cast hh
  exact ht.trans (mul_le_mul_of_nonneg_left (by change 0<ρ at hρ;linarith) (by positivity))
 obtain ⟨S,C,f,hp,hb,hs⟩:=w7 hd hf' (hg.xD hn' hl)
  (by omega) hρ hu hγ ((Nat.cast_le.mpr h₀).trans hc) he
 exact ⟨S,C,f,_,hp,(Nat.mul_le_mul_left M hb).trans hm,ha,hs⟩
lemma vy (h:∀ Z,0< Z→ kZ d Z):Many d:=by
 intro μ hμ _
 obtain ⟨Z,hZ⟩:=exists_nat_gt (1/μ)
 have hz:=(div_lt_iff₀ hμ).mp hZ
 have hZ':0< Z:=Nat.pos_of_ne_zero (by intro e; norm_num [e] at hz)
 obtain ⟨M,hm⟩:=h Z hZ'
 obtain ⟨A,a,hA,ha⟩:=wD d Z M
 obtain ⟨b,hb⟩:=hm A hA
 refine ⟨max a b,?_⟩
 intro n hn V W _ _ hv hw H G _ _ hd hg hf
 have hf':n≤ Z*(aC d H).card:=by
  exact_mod_cast (show (n:ℝ)≤ Z*((aC d H).card:ℝ) by
   linarith only [mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α:=ℝ) Z),
    mul_le_mul_of_nonneg_right hz.le (Nat.cast_nonneg (α:=ℝ) n)])
 obtain ⟨S,C,f,k,hp,hs,hk,hr⟩:=ha n (le_trans (le_max_left _ _) hn) V W hw H G hd hg hf'
 obtain ⟨T,ht,g,hg',he,hc⟩:=hb n (le_trans (le_max_right _ _) hn) V W hv hw H G
  hd hg hf' S f hp hs
 have hh:=Nat.le_of_mul_le_mul_left (hc.trans hk) hA
 exact (hr.extend ht he).eo hg' hd (by omega) (by omega)
end Kb
namespace Kb
open aD am aF
variable {V I:Type} [Fintype V] [Fintype I] {H:SimpleGraph V}
 {R:SimpleGraph I} {X S P Y:Finset V} {T B C:Finset I} {i:I}
 {d m k q j t r h:ℕ} {a b ε θ α δ:ℝ}
variable {v z:ℝ}
variable {Ω:Type} [Fintype Ω] {p:Law Ω} {L:Ω→ Finset I}
structure dR (p:Law Ω) (L:Ω→ Finset I) (m h:ℕ):Prop where
 az:∀ i,1 - h*(m:ℝ)/Fintype.card I≤ p.az (fun ω=> i∈ L ω)
 size:∀ ω (T:Finset I),T.card≤(T∩L ω).card+h*m
lemma dR.qG (p:Law Ω) (m:ℕ):
  dR p (fun _=>(Finset.univ:Finset I)) m 0:=by
 constructor
 ·intro i
  simp [Law.az,ax,Law.bQ]
 intro ω T
 simp
lemma lj (R:SimpleGraph I) (A T:Finset I):
  T∩aM R A Finset.univ=aM R A T:=by
 ext i
 simp [aT]
lemma dR.pC [Nonempty I] (hm:∀ i T,ae R i T≤ m) (x:V):
  dR (av (V→ I)) (fun σ=> aM R {σ x} Finset.univ) m 1:=by
 constructor
 ·intro i
  simp only [Law.az,aT,Finset.mem_univ,true_and,Finset.mem_singleton,forall_eq,
   Nat.cast_one,one_mul]
  rw [ls x (fun j=> ax (R.Adj i j)),fd,ep]
  have hh:(Fintype.card I:ℝ)≤(aq R i Finset.univ:ℝ)+m:=by
   exact_mod_cast (show Fintype.card I≤ aq R i Finset.univ+m from
    (Finset.card_univ.symm.trans (bj R i Finset.univ).symm).le.trans
     (Nat.add_le_add_left (hm i _) _))
  change _≤(aq R i Finset.univ:ℝ)/_
  rw [sub_le_iff_le_add,← add_div,le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos:0<(Fintype.card I:ℝ)),one_mul]
  exact hh
 intro σ T
 rw [lj]
 simpa only [Finset.card_singleton] using cz R
  (U:={σ x}) (S:=T) (fun i _=> hm i T)
lemma bb.x5 (c:bb d (Fintype.card I) m δ)
  (ht:T.Nonempty) (ht':T.card≤ d*m)
  (hq:0< q) (hh:h≤1) (hs:q+h≤ d+1) (hv:dR p L m h):
  let v:=p.avg fun ω=> cj q m (T∩L ω).card
  (T.card:ℝ)/Fintype.card I - δ≤ v∧
   (q+h≤ d→(T.card:ℝ)/Fintype.card I+bL d≤ v):=
 c.xv ht' hq hs rfl (wL hq c.pos ht hh
  (lt_of_le_of_lt (Nat.zero_le _) c.d1) hv.az (fun ω=> hv.size ω T))
end Kb
namespace Kb
open aD am aF
variable {V I:Type} [Fintype V] [Fintype I] {H:SimpleGraph V}
 {R:SimpleGraph I} {X S P Y:Finset V} {T B C:Finset I} {i:I}
 {d m k q j t r h:ℕ} {a b ε θ α δ:ℝ}
variable {v z:ℝ}
variable [Nonempty I] [DecidableRel H.Adj] {E:Finset V}
 {L:(V→ I)→ V→ Finset I} {key:V→ V} {x y z':V} {e:ℝ}
structure eh (H:SimpleGraph V) [DecidableRel H.Adj]
  (X P E:Finset V) (L:(V→ I)→ V→ Finset I) (d m:ℕ):Prop where
 sub:P⊆X
 good:Disjoint P E
 loss:∀ x∈ X,x∉E→∃ h:ℕ,h≤1∧
  (group H X x).card+h≤ d+1∧(x∈ P→(group H X x).card+h≤ d)∧
   dR (av (V→ I)) (fun σ=> L σ x) m h
def dU (H:SimpleGraph V) [DecidableRel H.Adj] (X:Finset V)
  (L:(V→ I)→ V→ Finset I) (m:ℕ) (T:Finset I) (x:V) (σ:V→ I):=
 cj (group H X x).card m (T∩L σ x).card
lemma eh.point (c:bb d (Fintype.card I) m δ)
  (hl:eh H X P E L d m) (ht:T.Nonempty) (ht':T.card≤ d*m) (hx:x∈ X):
  (T.card:ℝ)/Fintype.card I - δ+ax (x∈ P)*bL d - ax (x∈ E)
   ≤ (av _).avg (dU H X L m T x):=by
 have hg:0<(group H X x).card:=Finset.card_pos.mpr (Finset.insert_nonempty _ _)
 by_cases he:x∈ E
 ·have hn:x∉P:=Finset.disjoint_right.mp hl.good he
  apply le_trans _ ((av _).i1 fun σ _=>
   (iF hg c.pos (T∩L σ x).card).1)
  have hu:=(c.oq ht' rfl).2.2.2
  simp only [ax,hn,he,↓reduceIte,zero_mul,add_zero]
  linarith only [hu,c.rate,kA d]
 obtain ⟨h,hh,hs,hp,hv⟩:=hl.loss x hx he
 obtain ⟨h₁,h₂⟩:=c.x5 ht ht' hg hh hs hv
 simp only [ax,he,↓reduceIte,sub_zero]
 split
 ·rename_i hx'
  rw [one_mul]
  exact (add_le_add_left (sub_le_self _ c.rate.le) _).trans (h₂ (hp hx'))
 rw [zero_mul,add_zero]
 exact h₁
lemma eh.total (c:bb d (Fintype.card I) m δ)
  (hl:eh H X P E L d m) (ht:T.Nonempty) (ht':T.card≤ d*m):
  X.card*((T.card:ℝ)/Fintype.card I - δ)+P.card*bL d - E.card
   ≤∑x∈ X,(av _).avg (dU H X L m T x):=by
 have hh:=Finset.sum_le_sum (s:=X) fun x hx=> hl.point c ht ht' hx
 rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
  ← Finset.sum_mul,ep,ep] at hh
 have he:X.filter (·∈ P)=P:=by
  ext x
  exact Finset.mem_filter.trans (and_iff_right_of_imp fun h=> hl.sub h)
 rw [he] at hh
 exact (sub_le_sub_left (Nat.cast_le.mpr (Finset.card_le_card
  (show X.filter (·∈ E)⊆E from fun _ h=>(Finset.mem_filter.mp h).2))) _).trans hh
end Kb
namespace Kb
variable {V:Type} [Fintype V] {H:SimpleGraph V} [DecidableRel H.Adj]
 {S:Finset V} {x y:V} {t r:ℕ}
lemma iG (hx:x∈ ao H S r) (hy:y∈ ao H {x} t):
  y∈ ao H S (r+t):=by
 induction t generalizing y with
 | zero=> rwa [show y=x from Finset.mem_singleton.mp hy]
 | succ t ih=>
  obtain ⟨z,hz,he⟩:=d2.mp hy
  exact d2.mpr ⟨z,ih hz,he⟩
lemma kD (hy:y∈ ao H {x} t):x∈ ao H {y} t:=by
 induction t generalizing y with
 | zero=> exact Finset.mem_singleton.mpr (Finset.mem_singleton.mp hy).symm
 | succ t ih=>
  obtain ⟨z,hz,he⟩:=d2.mp hy
  have hy:z∈ ao H {y} 1:=
   d2.mpr ⟨y,Finset.mem_singleton_self _,he.imp Eq.symm SimpleGraph.Adj.symm⟩
  rw [Nat.add_comm]
  exact iG hy (ih hz)
lemma wW (h:y∉ao H {x} (t+r)):
  Disjoint (ao H {x} t) (ao H {y} r):=
 Finset.disjoint_left.mpr fun _ hu hv=> h (iG hu (kD hv))
end Kb
namespace Kb
open aD am aF
variable {V I:Type} [Fintype V] [Fintype I] {H:SimpleGraph V}
 {R:SimpleGraph I} {X S P Y:Finset V} {T B C:Finset I} {i:I}
 {d m k q j t r h:ℕ} {a b ε θ α δ:ℝ}
variable {v z:ℝ}
variable [Nonempty I] [DecidableRel H.Adj] {E:Finset V}
 {L:(V→ I)→ V→ Finset I} {key:V→ V} {x y z':V} {e:ℝ}
lemma vs {J:Type} [Fintype J] (hd:H.maxDegree≤ d)
  (A:J→ Finset V) (f:J→ V→(V→ I)→ℝ)
  (hf:∀ j,∀ x∈ A j,cT (ao H {x} 2) (f j x))
  (hu:∀ j,∀ x∈ A j,∀ σ,f j x σ∈ Set.Icc (0:ℝ) 1)
  (he:0≤ e)
  (hk:(Fintype.card J:ℝ)*(Fintype.card V*((d:ℝ)+1)^4)≤ e^2):
  ∃ σ,∀ j,|(∑x∈ A j,f j x σ) - (∑x∈ A j,(av _).avg (f j x))|≤ e:=by
 let g (j:J) (x:V) (σ:V→ I):=if x∈ A j then f j x σ else 0
 have hb (x:V) (_:x∈ Finset.univ):(ao H {x} 4).card≤(d+1)^4:=by
  simpa using fE hd {x} 4
 obtain ⟨σ,hσ⟩:=nJ I Finset.univ g hb
  (D:=fun x=> ao H {x} 2)
  (fun x _ y _ h=> wW (t:=2) (r:=2) h)
  (fun j _ x _ u v hx=> by
   by_cases h:x∈ A j
   ·simpa [g,h] using hf j x h u v hx
   simp [g,h])
  (fun j _ x _ σ=> by
   by_cases h:x∈ A j
   ·simpa [g,h] using hu j x h σ
   simp [g,h])
  he (by simpa only [Finset.card_univ,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using hk)
 refine ⟨σ,fun j=>?_⟩
 have ha (x:V):(av _).avg (g j x)=
   if x∈ A j then (av _).avg (f j x) else 0:=by
  by_cases h:x∈ A j
  ·simp [g,h]
  simp [g,h,Law.bQ]
 have h:=hσ j (Finset.mem_univ _)
 simp_rw [ha] at h
 have hm:Finset.univ.filter (·∈ A j)=A j:=by ext; simp
 simpa only [g,← Finset.sum_filter,hm] using h
lemma oX (x:V) (i:I):
  (av (V→ I)).avg (fun σ=> ax (σ x=i))=1/(Fintype.card I:ℝ):=by
 rw [ls x (fun j=> ax (j=i))]
 simp [fd,ax]
def fF (n k d:ℕ):ℝ:=((2:ℝ)^k+k)*(n*((d:ℝ)+1)^4)
lemma pw (c:bb d (Fintype.card I) m δ)
  (hd:H.maxDegree≤ d) (hl:eh H X P E L d m)
  (cE:∀ x∈ Y,key x∈ ao H {x} 2)
  (j6:∀ x∈ X,∀ σ τ,(∀y∈ ao H {x} 2,σ y=τ y)→ L σ x=L τ x)
  (he:0≤ e) (hk:fF (Fintype.card V) (Fintype.card I) d≤ e^2):
  ∃ σ,(∀i,|(aA Y (fun y=>σ (key y)) {i}:ℝ) -
    (Y.card:ℝ)/Fintype.card I|≤ e)∧
   ∀ T:Finset I,T.Nonempty→ T.card≤ d*m→
    X.card*((T.card:ℝ)/Fintype.card I - δ)+P.card*bL d - E.card
     ≤ (∑x∈ X,dU H X L m T x σ)+e:=by
 let A:(Finset I ⊕ I)→ Finset V:=Sum.elim (fun _=> X) (fun _=> Y)
 let f:(Finset I ⊕ I)→ V→(V→ I)→ℝ:=
  Sum.elim (dU H X L m) (fun i x σ=> ax (σ (key x)=i))
 have hf:∀ j,∀ x∈ A j,cT (ao H {x} 2) (f j x):=by
  rintro (T|i) x hx σ τ h
  ·change dU H X L m T x σ=dU H X L m T x τ
   unfold dU
   rw [j6 x hx σ τ h]
  change ax (σ (key x)=i)=ax (τ (key x)=i)
  rw [h _ (cE x hx)]
 have hu:∀ j,∀ x∈ A j,∀ σ,f j x σ∈ Set.Icc (0:ℝ) 1:=by
  rintro (T|i) x _ σ
  ·exact iF (Finset.card_pos.mpr (Finset.insert_nonempty _ _)) c.pos _
  exact ⟨fS _,jh _⟩
 obtain ⟨σ,hσ⟩:=vs hd A f hf hu he
  (by simpa [Fintype.card_sum,Fintype.card_finset,fF] using hk)
 refine ⟨σ,fun i=>?_,fun T ht ht'=>?_⟩
 ·have hh:=hσ (.inr i)
  change |(∑x∈ Y,ax (σ (key x)=i)) - (∑x∈ Y,
   (av _).avg (fun τ:V→ I=> ax (τ (key x)=i)))|≤ e at hh
  simp_rw [oX] at hh
  rw [ep,Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] at hh
  simpa only [aA,Finset.mem_singleton] using hh
 apply (hl.total c ht ht').trans
 exact neg_le_sub_iff_le_add.mp (abs_le.mp (hσ (.inl T))).1
end Kb
namespace Kb
open aD am aF
variable {V I:Type} [Fintype V] [Fintype I] {H:SimpleGraph V}
 {R:SimpleGraph I} {X S P Y:Finset V} {T B C:Finset I} {i:I}
 {d m k q j t r h:ℕ} {a b ε θ α δ:ℝ}
variable {v z:ℝ}
variable [Nonempty I] [DecidableRel H.Adj] {E:Finset V}
 {L:(V→ I)→ V→ Finset I} {key:V→ V} {x y z':V} {e:ℝ}
variable {A:Finset V} {f g:V→ I} {n:ℕ}
def bR (k d r:ℕ):=cv k d ((r+1)*(d+1))
structure ea (n k d r x p a l:ℕ) (e δ:ℝ):Prop where
 error:0≤ e
 variance:fF n k d≤ e^2
 margin:(x:ℝ)*δ+a+l+((k:ℝ)+2)*e+k*(bR k d r:ℝ)+x*(d/((r:ℝ)+1))
  < p*bL d
def dl (n:ℕ) (A Y:Finset V) (f g:V→ I) (i:I):=
 (n:ℝ)/Fintype.card I - aA A f {i} - aA Y g {i}
omit [Fintype V] in
lemma xS (hn:n=X.card+A.card+Y.card) (f g:V→ I):
  (X.card:ℝ)=∑ i,dl n A Y f g i:=by
 have hk:0<(Fintype.card I:ℝ):=Nat.cast_pos.mpr Fintype.card_pos
 unfold dl
 rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,kx,kx,
  Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_div_cancel₀ _ hk.ne',hn]
 push_cast
 ring
omit [Fintype V] [Nonempty I] in
lemma xR (hn:n=X.card+A.card+Y.card)
  (hy:|(aA Y g {i}:ℝ) - (Y.card:ℝ)/Fintype.card I|≤ e)
  (ha:(Fintype.card I:ℝ)*bR (Fintype.card I) d r+
   aA A f {i}+e<(X.card:ℝ)/Fintype.card I):
  (Fintype.card I:ℝ)*bR (Fintype.card I) d r< dl n A Y f g i:=by
 unfold dl
 rw [hn,Nat.cast_add,Nat.cast_add,add_div,add_div]
 linarith only [ha,(abs_le.mp hy).2,
  (show 0≤(A.card:ℝ)/Fintype.card I by positivity)]
omit [Fintype V] in
lemma xT (hn:n=X.card+A.card+Y.card) (f:V→ I)
  (hy:∀ i,|(aA Y g {i}:ℝ) - (Y.card:ℝ)/Fintype.card I|≤ e)
  (he:0≤ e) (T:Finset I):
  ∑ i∈ T,dl n A Y f g i≤
   X.card*((T.card:ℝ)/Fintype.card I)+A.card+Fintype.card I*e:=by
 have hh (i:I):dl n A Y f g i≤
   (X.card:ℝ)/Fintype.card I+(A.card:ℝ)/Fintype.card I+e:=by
  unfold dl
  rw [hn,Nat.cast_add,Nat.cast_add,add_div,add_div]
  linarith only [(abs_le.mp (hy i)).1,Nat.cast_nonneg (α:=ℝ) (aA A f {i})]
 apply (Finset.sum_le_sum (s:=T) fun i _=> hh i).trans
 rw [Finset.sum_const,nsmul_eq_mul,mul_add,mul_add]
 have ht:(T.card:ℝ)≤ Fintype.card I:=by exact_mod_cast Finset.card_le_univ T
 have hk:0<(Fintype.card I:ℝ):=Nat.cast_pos.mpr Fintype.card_pos
 have ha:=mul_le_mul_of_nonneg_right ht (show 0≤(A.card:ℝ)/Fintype.card I by positivity)
 rw [mul_div_cancel₀ _ hk.ne'] at ha
 have hx:(T.card:ℝ)*(X.card/(Fintype.card I:ℝ))=
   X.card*((T.card:ℝ)/Fintype.card I):=by ring
 rw [hx]
 exact add_le_add (add_le_add le_rfl ha) (mul_le_mul_of_nonneg_right ht he)
omit [Nonempty I] in
lemma ea.xi (w:ea (Fintype.card V) k d r X.card P.card A.card E.card e δ):
  (2:ℝ)^k*(X.card*((d:ℝ)+1)^2)≤ e^2:=by
 apply le_trans _ w.variance
 unfold fF
 exact mul_le_mul (le_add_of_nonneg_right (by positivity))
  (mul_le_mul (Nat.cast_le.mpr (Finset.card_le_univ _))
   (pow_le_pow_right₀ (by simp) (by decide:2≤4)) (by positivity) (by positivity))
  (by positivity) (by positivity)
omit [Fintype V] in
lemma ea.cut (w:ea k (Fintype.card I) d r X.card P.card A.card E.card e δ)
  (hn:n=X.card+A.card+Y.card) (f:V→ I)
  (hy:∀ i,|(aA Y g {i}:ℝ) - (Y.card:ℝ)/Fintype.card I|≤ e)
  (T:Finset I) (hs:X.card*((T.card:ℝ)/Fintype.card I - δ)+
   P.card*bL d - E.card≤ v+e):
  (∑i∈ T,dl n A Y f g i)+
   Fintype.card I*(bR (Fintype.card I) d r:ℝ)+e+X.card*(d/((r:ℝ)+1))< v:=by
 linarith only [hs,w.margin,xT hn f hy w.error T]
end Kb
namespace Kb
open aD am aF
variable {V I:Type} [Fintype V] [Fintype I] {H:SimpleGraph V}
 {R:SimpleGraph I} {X S P Y:Finset V} {T B C:Finset I} {i:I}
 {d m k q j t r h:ℕ} {a b ε θ α δ:ℝ}
variable {v z:ℝ}
variable [Nonempty I] [DecidableRel H.Adj] {E:Finset V}
 {L:(V→ I)→ V→ Finset I} {key:V→ V} {x y z':V} {e:ℝ}
variable {A:Finset V} {f g:V→ I} {n:ℕ}
lemma xr (c:bb d (Fintype.card I) m δ)
  (hd:H.maxDegree≤ d) (hl:eh H X P E L d m)
  (cE:∀ x∈ Y,key x∈ ao H {x} 2)
  (j6:∀ x∈ X,∀ σ τ,(∀y∈ ao H {x} 2,σ y=τ y)→ L σ x=L τ x)
  (hm:∀ i T,ae R i T≤ m)
  (ht:∀ σ,∀ T:Finset I,d*m< T.card→∀ x∈ X,
   (H.neighborFinset x∩X).card*m<(T∩L σ x).card)
  (hn:n=X.card+A.card+Y.card)
  (w:ea (Fintype.card V) (Fintype.card I) d r X.card P.card A.card E.card e δ)
  (ha:∀ i,(Fintype.card I:ℝ)*bR (Fintype.card I) d r+
   aA A f {i}+e<(X.card:ℝ)/Fintype.card I):
  ∃ σ g,(∀x∈ X,g x∈ L σ x)∧
   (∀x∈ X,∀ y∈ X,H.Adj x y→ R.Adj (g x) (g y))∧
   ∀ i,(aA X g {i}:ℝ)+aA A f {i}+
    aA Y (fun y=>σ (key y)) {i}≤
    (n:ℝ)/Fintype.card I+bR (Fintype.card I) d r:=by
 obtain ⟨σ,h₁,h₂⟩:=pw c hd hl cE j6 w.error w.variance
 let u (y):=σ (key y)
 obtain ⟨g,hg,hh,hg'⟩:=wT hd X (L σ) r (dl n A Y f u) hm c.d1
  (ht σ) (xS hn f u) (fun i=> xR hn (h₁ i) (ha i))
  w.error w.xi (fun T hT ht'=>
   ⟨fun x=> dU H X L m T x σ,
    fun _ _=> wS (Finset.card_pos.mpr (Finset.insert_nonempty _ _)) c.pos _,
    w.cut hn f h₁ T (h₂ T hT ht')⟩)
 refine ⟨σ,g,hg,hh,fun i=>?_⟩
 have hz:=hg' i
 unfold dl u at hz
 unfold bR
 linarith only [hz]
end Kb
namespace Kb
open aD am
variable {V I:Type} [Fintype V] [Fintype I] {H:SimpleGraph V} [DecidableRel H.Adj]
 {R:SimpleGraph I} {X S A P Y U T D:Finset V} {i:I} {x y z u v:V}
 {d m k r h t n:ℕ} {δ e:ℝ} {key:V→ V} {f:V→ I}
structure e6 (H:SimpleGraph V) [DecidableRel H.Adj] (S P:Finset V)
  (d:ℕ):Prop where
 aC:P⊆Kb.aC d H
 bX:∀ x∈ P,x∉ao H S 3
 apart:∀ x∈ P,∀ y∈ P,y∈ ao H {x} 4→ y=x
lemma xl (hd:H.maxDegree≤ d)
  (hs:S.card*(d+1)^3+t*(d+1)^4≤(aC d H).card):
  ∃ P,P.card=t∧e6 H S P d:=by
 induction t with
 | zero=> exact ⟨∅,rfl,by constructor<;> simp⟩
 | succ t ih=>
  rw [Nat.succ_mul] at hs
  obtain ⟨P,hp,hP⟩:=ih (by omega)
  have hlt:(ao H S 3∪ao H P 4).card<(aC d H).card:=by
   apply lt_of_le_of_lt (Finset.card_union_le _ _)
   apply lt_of_le_of_lt (Nat.add_le_add (fE hd S 3) (fE hd P 4))
   rw [hp]
   have:0<(d+1)^4:=by positivity
   omega
  obtain ⟨x,hx,hno⟩:=Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [Finset.mem_union,not_or] at hno
  have hn (y) (hy:y∈ P):x∉ao H {y} 4:=
   fun h=> hno.2 (iG (H:=H) (r:=0) (S:=P) hy h)
  have hnx:x∉P:=fun h=> hno.2 (kC (H:=H) (S:=P) (Nat.zero_le 4) h)
  refine ⟨insert x P,by rw [Finset.card_insert_of_notMem hnx,hp],
   Finset.insert_subset hx hP.aC,?_,?_⟩
  ·intro y hy
   rcases Finset.mem_insert.mp hy with rfl|hy
   ·exact hno.1
   exact hP.bX y hy
  intro y hy' z hz' hh
  rcases Finset.mem_insert.mp hy' with rfl|hy<;> rcases Finset.mem_insert.mp hz' with rfl|hz
  ·rfl
  ·exact (hn _ hz (kD hh)).elim
  ·exact (hn _ hy hh).elim
  exact hP.apart _ hy _ hz hh
lemma e6.da (s:e6 H S P d) (hx:x∈ P) (hz:z∈ P)
  (hy:y∈ ao H {x} 2) (hy':y∈ ao H {z} 2):z=x:=
 s.apart _ hx _ hz (iG hy (kD hy'))
lemma iC (e:H.Adj x y):y∈ ao H {x} 1:=
 fD (r:=0) (Finset.mem_singleton_self _) e
lemma iD (e:H.Adj x y) (e':H.Adj y z):z∈ ao H {x} 2:=
 fD (iC e) e'
lemma pr (hd:H.maxDegree≤ d) (hx:x∈ aC d H):
  ∃ U:Finset V,U.card≤2∧(∀y∈ U,H.Adj x y)∧
   (∀y∈ U,∀ z∈ U,¬ H.Adj y z)∧(H.degree x< d∨2≤ U.card):=by
 rcases lF hd hx with h|⟨y,z,hy,hz,hne,he⟩
 ·exact ⟨∅,by simp [h]⟩
 refine ⟨{y,z},by simp [hne],?_,?_,Or.inr (by simp [hne])⟩
 ·intro w hw
  simp only [Finset.mem_insert,Finset.mem_singleton] at hw
  rcases hw with rfl|rfl<;> assumption
 intro u hu v hv
 simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
 rcases hu with rfl|rfl<;> rcases hv with rfl|rfl
 ·exact fun h=> h.ne rfl
 ·exact he
 ·exact fun h=> he h.symm
 ·exact fun h=> h.ne rfl
end Kb
namespace Kb
open aD am
variable {V I:Type} [Fintype V] [Fintype I] {H:SimpleGraph V} [DecidableRel H.Adj]
 {R:SimpleGraph I} {X S A P Y U T D:Finset V} {i:I} {x y z u v:V}
 {d m k r h t n:ℕ} {δ e:ℝ} {key:V→ V} {f:V→ I}
structure df (H:SimpleGraph V) [DecidableRel H.Adj] (S P Y:Finset V)
  (key:V→ V) (d:ℕ):Prop where
 centers:e6 H S P d
 size:Y.card≤ P.card*2
 node:∀ y∈ Y,key y∈ P∧H.Adj (key y) y
 indep:∀ y∈ Y,∀ z∈ Y,¬ H.Adj y z
 gain:∀ x∈ P,H.degree x< d∨2≤(H.neighborFinset x∩Y).card
lemma e6.xt (s:e6 H S P d) (hd:H.maxDegree≤ d):
  ∃ Y key,df H S P Y key d:=by
 have hp (x):∃ U:Finset V,x∈ P→ U.card≤2∧(∀y∈ U,H.Adj x y)∧
   (∀y∈ U,∀ z∈ U,¬ H.Adj y z)∧(H.degree x< d∨2≤ U.card):=by
  by_cases h:x∈ P
  ·obtain ⟨W,hw⟩:=pr hd (s.aC h)
   exact ⟨W,fun _=> hw⟩
  exact ⟨∅,fun hc=>(h hc).elim⟩
 choose U hu using hp
 let Y:=P.biUnion U
 have hk (y):∃ x,y∈ Y→ x∈ P∧y∈ U x:=by
  by_cases h:y∈ Y
  ·obtain ⟨x,hx,hy⟩:=Finset.mem_biUnion.mp h
   exact ⟨x,fun _=>⟨hx,hy⟩⟩
  exact ⟨y,fun h'=>(h h').elim⟩
 choose key cE using hk
 have hl (y) (hy:y∈ Y):=(hu (key y) (cE y hy).1).2.1 y (cE y hy).2
 refine ⟨Y,key,s,?_,fun y hy=>⟨(cE y hy).1,hl y hy⟩,?_,?_⟩
 ·apply Finset.card_biUnion_le.trans
  simpa only [Finset.sum_const,smul_eq_mul] using
   Finset.sum_le_sum (s:=P) (fun x hx=>(hu x hx).1)
 ·intro y hy z hz e
  have he:key z=key y:=s.da (cE y hy).1 (cE z hz).1
   (iD (hl y hy) e) (cP (iC (hl z hz)))
  exact (hu (key y) (cE y hy).1).2.2.1 _ (cE y hy).2 _
   (he ▸ (cE z hz).2) e
 intro x hx
 apply (hu x hx).2.2.2.imp_right
 refine fun h=> h.trans (Finset.card_le_card ?_)
 intro y hy
 exact Finset.mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr ((hu x hx).2.1 y hy),
  Finset.mem_biUnion.mpr ⟨x,hx,hy⟩⟩
lemma df.vW (s:df H S P Y key d) (hy:y∈ Y):
  key y∈ ao H {y} 1:=iC (s.node y hy).2.symm
lemma df.xh (s:df H S P Y key d) (hy:y∈ Y) (hz:z∈ Y)
  (e:H.Adj x y) (e':H.Adj x z):key z=key y:=
 s.centers.da (s.node y hy).1 (s.node z hz).1
  (iD (s.node y hy).2 e.symm) (iD (s.node z hz).2 e'.symm)
lemma df.far (s:df H S P Y key d) (hy:y∈ Y):y∉ao H S 2:=
 fun h=> s.centers.bX _ (s.node y hy).1 (fD h (s.node y hy).2.symm)
lemma df.eV (s:df H S P Y key d) (hx:x∈ P):x∉Y:=by
 intro h
 have hc:=s.centers.da hx (s.node x h).1
  (cP (cP (r:=0) (Finset.mem_singleton_self _)))
  (cP (iC (s.node x h).2))
 exact (s.node x h).2.ne hc
end Kb
namespace Kb
open aD am
variable {V I:Type} [Fintype V] [Fintype I] {H:SimpleGraph V} [DecidableRel H.Adj]
 {R:SimpleGraph I} {X S A P Y U T D:Finset V} {i:I} {x y z u v:V}
 {d m k r h t n:ℕ} {δ e:ℝ} {key:V→ V} {f:V→ I}
def a4 (H:SimpleGraph V) [DecidableRel H.Adj] (S:Finset V):=
 ao H S 1 \ S
structure a3 (H:SimpleGraph V) [DecidableRel H.Adj]
  (S A P Y X:Finset V) (key:V→ V) (d:ℕ):Prop extends df H S P Y key d where
 frontier:A=a4 H S
 a8:X=Finset.univ \ (ao H S 1∪Y)
lemma kn:x∈ a4 H S↔x∉S∧∃ y∈ S,H.Adj x y:=by
 change x∈ ao H S (0+1) \ S↔_
 rw [Finset.mem_sdiff,d2]
 constructor
 ·rintro ⟨⟨y,hy,he⟩,hx⟩
  rcases he with rfl|he
  ·exact (hx hy).elim
  exact ⟨hx,y,hy,he.symm⟩
 rintro ⟨hx,y,hy,he⟩
 exact ⟨⟨y,hy,Or.inr he.symm⟩,hx⟩
lemma i0 (hd:H.maxDegree≤ d) (S:Finset V):
  (a4 H S).card≤ S.card*d:=by
 have hh:=Finset.card_sdiff_add_card_eq_card
  (show S⊆ao H S 1 from kC (r:=0) (by decide:0≤1))
 have hc:=fE hd S 1
 rw [pow_one,mul_add,mul_one] at hc
 unfold a4
 omega
variable (s:a3 H S A P Y X key d)
include s
lemma a3.ix (hx:x∈ A):x∈ ao H S 1∧x∉S:=by
 rw [s.frontier] at hx
 exact Finset.mem_sdiff.mp hx
lemma a3.iA:x∈ X↔x∉ao H S 1∧x∉Y:=by
 rw [s.a8]
 simp
lemma a3.bh:X∪A∪Y=Finset.univ \ S:=by
 have hh:S⊆ao H S 1:=kC (r:=0) (by decide:0≤1)
 have hy:∀ y∈ Y,y∉ao H S 1:=fun y h h'=> s.far h (cP h')
 ext x
 rw [Finset.mem_union,Finset.mem_union,s.iA]
 have hs:=@hh x
 have ht:=hy x
 rw [s.frontier,a4]
 simp only [Finset.mem_sdiff,Finset.mem_univ,true_and]
 tauto
lemma a3.disjoint:Disjoint X A∧Disjoint (X∪A) Y:=by
 refine ⟨Finset.disjoint_left.mpr fun x hx ha=>(s.iA.mp hx).1 (s.ix ha).1,
  Finset.disjoint_left.mpr fun x hx hy=>?_⟩
 rcases Finset.mem_union.mp hx with hx|ha
 ·exact (s.iA.mp hx).2 hy
 exact s.far hy (cP (s.ix ha).1)
lemma a3.order:
  Fintype.card V - S.card=X.card+A.card+Y.card:=by
 have hh:=congrArg Finset.card s.bh
 rw [Finset.card_union_of_disjoint s.disjoint.2,Finset.card_union_of_disjoint s.disjoint.1,
  Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ] at hh
 exact hh.symm
lemma a3.pt:P⊆X:=
 fun _ hx=> s.iA.mpr ⟨fun h=> s.centers.bX _ hx (cP (cP h)),s.eV hx⟩
lemma a3.kJ (hy:y∈ Y) (ha:x∈ A):¬ H.Adj x y:=
 fun he=> s.far hy (fD (s.ix ha).1 he)
end Kb
namespace Kb
open aD am
variable {V I:Type} [Fintype V] [Fintype I] {H:SimpleGraph V} [DecidableRel H.Adj]
 {R:SimpleGraph I} {X S A P Y U T D:Finset V} {i:I} {x y z u v:V}
 {d m k r h t n:ℕ} {δ e:ℝ} {key:V→ V} {f:V→ I}
variable {σ τ:V→ I}
def cY (Y:Finset V) (key:V→ V) (f σ:V→ I) (y:V):=
 if y∈ Y then σ (key y) else f y
def c8 (H:SimpleGraph V) [DecidableRel H.Adj] (R:SimpleGraph I)
  (A Y:Finset V) (key:V→ V) (f σ:V→ I) (x:V):=
 aM R ((H.neighborFinset x∩(A∪Y)).image (cY Y key f σ)) Finset.univ
lemma ks:i∈ c8 H R A Y key f σ x↔
  ∀ y∈ A∪Y,H.Adj x y→ R.Adj i (cY Y key f σ y):=by
 simp only [c8,aT,Finset.mem_univ,true_and,Finset.forall_mem_image,
  Finset.mem_inter,SimpleGraph.mem_neighborFinset,and_imp]
 constructor
 ·intro h y hy he
  exact h he hy
 ·intro h y he hy
  exact h y hy he
variable (s:a3 H S A P Y X key d)
include s
omit [Fintype I] in
lemma a3.p4 (hx:x∈ A):
  cY Y key f σ x=f x:=
 if_neg (Finset.disjoint_left.mp s.disjoint.2 (Finset.mem_union_right _ hx))
lemma a3.vu (R:SimpleGraph I) (f:V→ I)
  (hc:∀ y∈ ao H {x} 2,σ y=τ y):
  c8 H R A Y key f σ x=c8 H R A Y key f τ x:=by
 unfold c8
 suffices he:(H.neighborFinset x∩(A∪Y)).image (cY Y key f σ)=
   (H.neighborFinset x∩(A∪Y)).image (cY Y key f τ) by rw [he]
 apply Finset.image_congr
 intro y hy
 by_cases h:y∈ Y
 ·exact (if_pos h).trans ((hc _ (iD
   ((H.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1)
   (s.node y h).2.symm)).trans (if_pos h).symm)
 exact (if_neg h).trans (if_neg h).symm
lemma a3.d1 (hd:H.maxDegree≤ d) (hm:∀ i T,ae R i T≤ m)
  {B:Finset I} (ht:d*m< B.card) (x:V):
  (H.neighborFinset x∩X).card*m<(B∩c8 H R A Y key f σ x).card:=by
 let U:=H.neighborFinset x∩(A∪Y)
 have h₁:(H.neighborFinset x∩X).card+U.card≤ d:=by
  have h₀:Disjoint X (A∪Y):=
   Finset.disjoint_union_right.mpr ⟨s.disjoint.1,s.disjoint.2.mono_left Finset.subset_union_left⟩
  rw [← Finset.card_union_of_disjoint
   (h₀.mono (Finset.inter_subset_right (s₁:=H.neighborFinset x)) Finset.inter_subset_right)]
  exact (Finset.card_le_card (Finset.union_subset Finset.inter_subset_left
   Finset.inter_subset_left)).trans ((H.degree_le_maxDegree _).trans hd)
 have hh:=cz R (S:=B) (U:=U.image (cY Y key f σ))
  (fun i _=> hm i B)
 have h₂:=Nat.mul_le_mul_right m ((Nat.add_le_add_left
  (Finset.card_image_le (s:=U) (f:=cY Y key f σ)) _).trans h₁)
 rw [add_mul] at h₂
 rw [c8,lj]
 change _<(aM R (U.image (cY Y key f σ)) B).card
 omega
end Kb
namespace Kb
open aD am
variable {V I:Type} [Fintype V] [Fintype I] {H:SimpleGraph V} [DecidableRel H.Adj]
 {R:SimpleGraph I} {X S A P Y U T D:Finset V} {i:I} {x y z u v:V}
 {d m k r h t n:ℕ} {δ e:ℝ} {key:V→ V} {f:V→ I}
variable {σ τ:V→ I}
variable (s:a3 H S A P Y X key d)
include s
lemma a3.qK (x:V):
  (group H X x).card+(H.neighborFinset x∩Y).card≤ H.degree x+1:=by
 rw [group,Finset.card_insert_of_notMem (fun h=>
  H.notMem_neighborFinset_self x (Finset.mem_inter.mp h).1)]
 have hxy:Disjoint X Y:=s.disjoint.2.mono_left Finset.subset_union_left
 have he:(H.neighborFinset x∩X).card+(H.neighborFinset x∩Y).card≤ H.degree x:=by
  rw [← Finset.card_union_of_disjoint (hxy.mono Finset.inter_subset_right
   Finset.inter_subset_right)]
  exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
 omega
lemma a3.pure (hx:x∉ao H S 2) (hy:y∈ A∪Y)
  (he:H.Adj x y):y∈ Y:=by
 rcases Finset.mem_union.mp hy with hy|hy
 ·exact (hx (fD (s.ix hy).1 he.symm)).elim
 exact hy
lemma a3.qF (hx:x∉ao H S 2)
  (hn:¬ (H.neighborFinset x∩Y).Nonempty) (R:SimpleGraph I) (f:V→ I):
  (fun σ=> c8 H R A Y key f σ x)=fun _=> Finset.univ:=by
 funext σ
 ext i
 rw [ks]
 refine iff_of_true (fun y hy e=>(hn ⟨y,Finset.mem_inter.mpr
  ⟨(H.mem_neighborFinset _ _).mpr e,s.pure hx hy e⟩⟩).elim) (Finset.mem_univ _)
lemma a3.v8 (hx:x∉ao H S 2) (hy:y∈ Y) (e:H.Adj x y)
  (R:SimpleGraph I) (f:V→ I):
  (fun σ=> c8 H R A Y key f σ x)=
   fun σ=> aM R {σ (key y)} Finset.univ:=by
 funext σ
 ext i
 rw [ks]
 simp only [aT,Finset.mem_univ,true_and,Finset.mem_singleton,forall_eq]
 constructor
 ·intro h
  simpa [cY,hy] using h y (Finset.mem_union_right _ hy) e
 intro h z hz e'
 have hz':=s.pure hx hz e'
 simpa only [cY,hz',↓reduceIte,s.xh hy hz' e e'] using h
lemma a3.kQ [Nonempty I] (hd:H.maxDegree≤ d)
  (hm:∀ i T,ae R i T≤ m) (f:V→ I):
  eh H X P (ao H S 2) (c8 H R A Y key f) d m:=by
 refine ⟨s.pt,Finset.disjoint_left.mpr fun x hx h=>
  s.centers.bX x hx (cP h),fun x _ hx=>?_⟩
 have hg:=s.qK x
 have hu:=(H.degree_le_maxDegree x).trans hd
 by_cases h:(H.neighborFinset x∩Y).Nonempty
 ·have h₁:=Finset.card_pos.mpr h
  obtain ⟨y,hy⟩:=h
  obtain ⟨he,hy⟩:=Finset.mem_inter.mp hy
  refine ⟨1,le_rfl,by omega,fun hp=>?_,?_⟩
  ·have:=s.gain x hp
   omega
  rw [s.v8 hx hy ((H.mem_neighborFinset _ _).mp he) R f]
  exact dR.pC hm _
 refine ⟨0,by decide,by omega,fun hp=>?_,?_⟩
 ·have:=s.gain x hp
  rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty] at this
  omega
 rw [s.qF hx h R f]
 exact dR.qG _ _
end Kb
namespace Kb
open aD am
variable {V I:Type} [Fintype V] [Fintype I] {H:SimpleGraph V} [DecidableRel H.Adj]
 {R:SimpleGraph I} {X S A P Y U T D:Finset V} {i:I} {x y z u v:V}
 {d m k r h t n:ℕ} {δ e:ℝ} {key:V→ V} {f:V→ I}
variable {σ τ:V→ I}
def bH (H:SimpleGraph V) (R:SimpleGraph I) (A:Finset V) (f:V→ I):Prop:=
 ∀ x∈ A,∀ y∈ A,H.Adj x y→ R.Adj (f x) (f y)
omit [Fintype V] [Fintype I] [DecidableRel H.Adj] in
lemma bH.fT {g b:V→ I} (h₁:bH H R A f) (h₂:bH H R Y g)
  (hf:∀ x∈ A,b x=f x) (hg:∀ x∈ Y,b x=g x)
  (ha:∀ x∈ A,∀ y∈ Y,H.Adj x y→ R.Adj (f x) (g y)):
  bH H R (A∪Y) b:=by
 intro u hu v hv he
 rcases Finset.mem_union.mp hu with h|h<;> rcases Finset.mem_union.mp hv with h'|h'
 ·rw [hf _ h,hf _ h'];exact h₁ _ h _ h' he
 ·rw [hf _ h,hg _ h'];exact ha _ h _ h' he
 ·rw [hg _ h,hf _ h'];exact (ha _ h' _ h he.symm).symm
 rw [hg _ h,hg _ h'];exact h₂ _ h _ h' he
omit [Fintype V] [Fintype I] in
lemma kw {g b:V→ I} (hd:Disjoint A Y)
  (hf:∀ x∈ A,b x=f x) (hg:∀ x∈ Y,b x=g x) (i:I):
  (aA (A∪Y) b {i}:ℝ)=aA A f {i}+(aA Y g {i}:ℝ):=by
 have he:(A∪Y).filter (fun x=> b x∈({i}:Finset I))=
   A.filter (fun x=> f x∈({i}:Finset I))∪Y.filter (fun x=> g x∈({i}:Finset I)):=by
  rw [Finset.filter_union,Finset.filter_congr (s:=A)
   (q:=fun x=> f x∈({i}:Finset I)) (fun x hx=> by rw [hf _ hx]),
   Finset.filter_congr (s:=Y) (q:=fun x=> g x∈({i}:Finset I))
    (fun x hx=> by rw [hg _ hx])]
 rw [aA,he,Finset.card_union_of_disjoint (hd.mono (Finset.filter_subset _ _)
  (Finset.filter_subset _ _)),Nat.cast_add]
 rfl
variable (s:a3 H S A P Y X key d)
include s
lemma a3.split:X∪(A∪Y)=Finset.univ \ S∧
  Disjoint X (A∪Y)∧Disjoint A Y:=by
 rw [← Finset.union_assoc]
 exact ⟨s.bh,Finset.disjoint_union_right.mpr
  ⟨s.disjoint.1,s.disjoint.2.mono_left Finset.subset_union_left⟩,
  s.disjoint.2.mono_left Finset.subset_union_right⟩
lemma a3.fT (hf:bH H R A f) {g:V→ I} (hg:bH H R X g)
  (hl:∀ x∈ X,g x∈ c8 H R A Y key f σ x):
  ∃ b,bH H R (Finset.univ \ S) b∧(∀x∈ A,b x=f x)∧
   ∀ i,(aA (Finset.univ \ S) b {i}:ℝ)=
    (aA X g {i}:ℝ)+aA A f {i}+
     aA Y (fun y=>σ (key y)) {i}:=by
 let a:=cY Y key f σ
 have ha:∀ x∈ A,a x=f x:=fun x hx=> s.p4 hx
 have hy:∀ y∈ Y,a y=σ (key y):=fun _ h=> if_pos h
 have hf':bH H R (A∪Y) a:=
  hf.fT (g:=fun y=>σ (key y)) (fun _ h _ h' e=>(s.indep _ h _ h' e).elim) ha hy
   (fun _ h _ h' e=>(s.kJ h' h e).elim)
 let b:=fun x=> if x∈ X then g x else a x
 have h₁:∀ x∈ X,b x=g x:=fun _ h=> if_pos h
 have h₂:∀ x∈ A∪Y,b x=a x:=fun _ h=> if_neg
  (Finset.disjoint_right.mp s.split.2.1 h)
 rw [← s.split.1]
 refine ⟨b,hg.fT hf' h₁ h₂ (fun _ h=> ks.mp (hl _ h)),fun x hx=>
  (h₂ x (Finset.mem_union_left _ hx)).trans (ha x hx),fun i=>?_⟩
 rw [kw s.split.2.1 h₁ h₂,kw (g:=fun y=>σ (key y))
  s.split.2.2 ha hy,add_assoc]
end Kb
namespace Kb
open aD am
variable {V I:Type} [Fintype V] [Fintype I] {H:SimpleGraph V} [DecidableRel H.Adj]
 {R:SimpleGraph I} {X S A P Y U T D:Finset V} {i:I} {x y z u v:V}
 {d m k r h t n:ℕ} {δ e:ℝ} {key:V→ V} {f:V→ I}
variable {σ τ:V→ I}
variable [Nonempty I] {s p a l:ℕ}
structure eb (n k d r s p:ℕ) (e δ:ℝ):Prop where
 ak:ea n k d r n p (s*d) (s*(d+1)^2) e δ
 aU:2*(s*(d+1)+p*2)≤ n
 aP:k*(bR k d r:ℝ)+e<(n:ℝ)/(4*k)
lemma eb.restrict (w:eb n k d r s p e δ) (hδ:0≤δ)
  (ht:t≤ n) (ha:a≤ s*d) (hl:l≤ s*(d+1)^2):
  ea n k d r t p a l e δ:=by
 refine ⟨w.ak.error,w.ak.variance,?_⟩
 have hh:=Nat.cast_le (α:=ℝ) |>.mpr ht
 linarith only [w.ak.margin,Nat.cast_le (α:=ℝ) |>.mpr ha,
  Nat.cast_le (α:=ℝ) |>.mpr hl,mul_le_mul_of_nonneg_right hh hδ,
  mul_le_mul_of_nonneg_right hh (show 0≤ d/((r:ℝ)+1) by positivity)]
lemma eb.wr (w:eb n k d r s p e δ) (hk:0< k)
  (hu:n≤2*t) {z:ℝ} (hz:z≤(n:ℝ)/(4*k)):
  k*(bR k d r:ℝ)+z+e<(t:ℝ)/k:=by
 have ht:(n:ℝ)≤2*t:=by exact_mod_cast hu
 have hl:(n:ℝ)/(4*k)+(n:ℝ)/(4*k)≤(t:ℝ)/k:=by
  field_simp
  linarith
 linarith only [hl,hz,w.aP]
lemma a3.aU (s':a3 H S A P Y X key d)
  (hd:H.maxDegree≤ d)
  (w:eb (Fintype.card V) k d r S.card P.card e δ):
  Fintype.card V≤2*X.card:=by
 have hh:=s'.order
 have h₁:A.card≤ S.card*d:=s'.frontier ▸ i0 hd S
 have h₂:=w.aU
 rw [mul_add S.card,mul_one] at h₂
 have:=s'.size
 omega
lemma a3.gN (s':a3 H S A P Y X key d)
  (hd:H.maxDegree≤ d) (c:bb d (Fintype.card I) m δ)
  (hm:∀ i T,ae R i T≤ m) (hf:bH H R A f)
  (ha:∀ i,(aA A f {i}:ℝ)≤(Fintype.card V:ℝ)/(4*Fintype.card I))
  (w:eb (Fintype.card V) (Fintype.card I) d r S.card P.card e δ):
  ∃ b,bH H R (Finset.univ \ S) b∧(∀x∈ A,b x=f x)∧
   ∀ i,(aA (Finset.univ \ S) b {i}:ℝ)≤
    ((Fintype.card V - S.card:ℕ):ℝ)/Fintype.card I+bR (Fintype.card I) d r:=by
 have hh:A.card≤ S.card*d:=by rw [s'.frontier];exact i0 hd S
 obtain ⟨σ,g,hl,hg,hb⟩:=xr c hd (s'.kQ hd hm f)
  (fun y hy=> cP (s'.vW hy))
  (fun _ _ _ _=> s'.vu R f) hm (fun _ _ ht x _=> s'.d1 hd hm ht x)
  s'.order (w.restrict c.rate.le (Finset.card_le_univ _) hh (fE hd S 2))
  (fun i=> w.wr Fintype.card_pos (s'.aU hd w) (ha i))
 obtain ⟨b,h,hf',hp⟩:=s'.fT hf hg hl
 exact ⟨b,h,hf',fun i=>(hp i).le.trans (hb i)⟩
end Kb
namespace Kb
open aD am
variable {V I:Type} [Fintype V] [Fintype I] {H:SimpleGraph V} [DecidableRel H.Adj]
 {R:SimpleGraph I} {X S A P Y U T D:Finset V} {i:I} {x y z u v:V}
 {d m k r h t n:ℕ} {δ e:ℝ} {key:V→ V} {f:V→ I}
variable {σ τ:V→ I}
variable [Nonempty I] {s p a l:ℕ}
variable {J M Z F:ℕ}
structure bO (d Z J M r:ℕ) (δ:ℝ):Prop where
 aV:8≤ J
 aC:2*Z*(d+1)^4≤ J
 base:4*(d+1)≤ M
 avoid:2*Z*(d+1)^3≤ M
 pos:0<δ
 tiny:δ≤1/16
 gain:10*(J:ℝ)*δ< bL d
 initial:(d:ℝ)+((d:ℝ)+1)^2≤δ*M
 ranks:d/((r:ℝ)+1)≤δ
lemma o0 (d Z:ℕ):
  ∃ J M r δ,bO d Z J M r δ:=by
 let J:=8+2*Z*(d+1)^4
 have hj:0< J:=by unfold J;positivity
 have hq:=kA d
 let δ:=min (1/16:ℝ) (bL d/(20*J))
 have hδ:0<δ:=by unfold δ;positivity
 obtain ⟨D,hD⟩:=exists_nat_ge (((d:ℝ)+((d:ℝ)+1)^2)/δ)
 obtain ⟨r,hr⟩:=exists_nat_ge ((d:ℝ)/δ)
 let M:=D+4*(d+1)+2*Z*(d+1)^3
 refine ⟨J,M,r,δ,by unfold J;omega,by unfold J;omega,by unfold M;omega,
  by unfold M;omega,hδ,min_le_left _ _,?_,?_,?_⟩
 ·have h:=(le_div_iff₀ (show 0<(20:ℝ)*J by positivity)).mp
   (show δ≤_ from min_le_right _ _)
  linarith
 ·rw [mul_comm,← div_le_iff₀ hδ]
  exact hD.trans (Nat.cast_le.mpr (show D≤ M by unfold M;omega))
 rw [div_le_iff₀ (by positivity)]
 linarith only [(div_le_iff₀ hδ).mp hr,hδ]
lemma bO.pp (b:bO d Z J M r δ)
  (hs:M*s≤ n) (hf:n≤ Z*F) (hz:0< Z):
  s*(d+1)^3+n/J*(d+1)^4≤ F:=by
 apply Nat.le_of_mul_le_mul_left _ (show 0<2*Z by positivity)
 have h₁:=(Nat.mul_le_mul_right s b.avoid).trans hs
 have h₂:=(Nat.mul_le_mul_right (n/J) b.aC).trans (Nat.mul_div_le n J)
 rw [mul_add,mul_left_comm _ s,mul_left_comm (2*Z) (n/J),mul_comm s,mul_comm (n/J)]
 rw [mul_assoc 2 Z F]
 omega
lemma bO.aU (b:bO d Z J M r δ) (hs:M*s≤ n):
  2*(s*(d+1)+n/J*2)≤ n:=by
 have h₁:=(Nat.mul_le_mul_right s b.base).trans hs
 have h₂:=(Nat.mul_le_mul_right (n/J) b.aV).trans (Nat.mul_div_le n J)
 rw [mul_assoc,mul_comm (d+1)] at h₁
 omega
lemma bO.u1 (b:bO d Z J M r δ) (hs:M*s≤ n):
  ((s*d:ℕ):ℝ)+((s*(d+1)^2:ℕ):ℝ)≤δ*n:=by
 have hh:(M:ℝ)*s≤ n:=by exact_mod_cast hs
 push_cast
 linarith only [mul_le_mul_of_nonneg_left hh b.pos.le,
  mul_le_mul_of_nonneg_left b.initial (Nat.cast_nonneg (α:=ℝ) s)]
lemma bO.pq (b:bO d Z J M r δ) (hn:J≤ n):
  5*δ*n<((n/J:ℕ):ℝ)*bL d:=by
 have hj:0< J:=by have:=b.aV;omega
 have hp:0< n/J:=Nat.div_pos hn hj
 have h:(n:ℝ)≤2*J*((n/J:ℕ):ℝ):=by exact_mod_cast fc hj hn
 linarith only [mul_le_mul_of_nonneg_left h b.pos.le,
  mul_lt_mul_of_pos_left b.gain (Nat.cast_pos.mpr hp)]
end Kb
namespace Kb
open aD am
variable {V I:Type} [Fintype V] [Fintype I] {H:SimpleGraph V} [DecidableRel H.Adj]
 {R:SimpleGraph I} {X S A P Y U T D:Finset V} {i:I} {x y z u v:V}
 {d m k r h t n:ℕ} {δ e:ℝ} {key:V→ V} {f:V→ I}
variable {σ τ:V→ I}
variable [Nonempty I] {s p a l:ℕ}
variable {J M Z F:ℕ}
lemma xj (k d r:ℕ) (hδ:0<δ):
  ∃ N:ℕ,∀ n≥ N,∃ e:ℝ,0≤ e∧fF n k d≤ e^2∧
   ((k:ℝ)+2)*e≤δ*n∧(k:ℝ)^2*bR k d r≤δ*n:=by
 let u:=δ/((k:ℝ)+2)
 have hu:0< u:=by unfold u;positivity
 let c:=((2:ℝ)^k+k)*((d:ℝ)+1)^4
 obtain ⟨N₁,h₁⟩:=exists_nat_ge (c/u^2)
 obtain ⟨N₂,h₂⟩:=exists_nat_ge ((k:ℝ)^2*bR k d r/δ)
 refine ⟨N₁+N₂,fun n hn=>⟨u*n,by positivity,?_,?_,?_⟩⟩
 ·have hl:=(div_le_iff₀ (show 0< u^2 by positivity)).mp
   (h₁.trans (Nat.cast_le.mpr (show N₁≤ n by omega)))
  apply le_trans (b:=c*n)
  ·exact le_of_eq (by unfold fF c;ring)
  apply (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)).trans_eq
  ring
 ·rw [← mul_assoc]
  unfold u
  rw [mul_div_cancel₀ _ (by positivity)]
 rw [mul_comm δ]
 exact (div_le_iff₀ hδ).mp (h₂.trans (Nat.cast_le.mpr (show N₂≤ n by omega)))
lemma bO.gO (b:bO d Z J M r δ) (k:ℕ) (hk:0< k):
  ∃ N:ℕ,∀ n≥ N,∀ s,M*s≤ n→∃ e,eb n k d r s (n/J) e δ:=by
 obtain ⟨N,hN⟩:=xj k d r b.pos
 refine ⟨J+N,?_⟩
 intro n hn s hs
 obtain ⟨e,he,he',hu,hv⟩:=hN n (by omega)
 have hk':(1:ℝ)≤ k:=by exact_mod_cast hk
 have hn':0<(n:ℝ):=Nat.cast_pos.mpr (by have:=b.aV;omega)
 have hl:(k:ℝ)*bR k d r≤δ*n:=
  (mul_le_mul_of_nonneg_right (le_self_pow₀ hk' (by decide:(2:ℕ)≠0))
   (Nat.cast_nonneg _)).trans hv
 refine ⟨e,⟨he,he',?_⟩,b.aU hs,?_⟩
 ·linarith only [hu,hl,b.u1 hs,b.pq (show J≤ n by omega),
   mul_le_mul_of_nonneg_left b.ranks hn'.le]
 rw [lt_div_iff₀ (by positivity)]
 linarith only [hu,hv,he,hn',mul_le_mul_of_nonneg_right b.tiny hn'.le]
end Kb
namespace Kb
open aD am
variable {V I:Type} [Fintype V] [Fintype I] {H:SimpleGraph V} [DecidableRel H.Adj]
 {R:SimpleGraph I} {X S A P Y U T D:Finset V} {i:I} {x y z u v:V}
 {d m k r h t n:ℕ} {δ e:ℝ} {key:V→ V} {f:V→ I}
variable {σ τ:V→ I}
variable [Nonempty I] {s p a l:ℕ}
variable {J M Z F:ℕ}
lemma qy (K:ℕ) {Q:ℕ→ℕ→ Prop}
  (h:∀ k,0< k→∃ N,∀ n≥ N,Q k n):
  ∃ N,∀ k,0< k→ k≤ K→∀ n≥ N,Q k n:=by
 induction K with
 | zero=> exact ⟨0,fun _ hk hk'=> by omega⟩
 | succ K ih=>
  obtain ⟨N,hN⟩:=ih
  obtain ⟨M,hM⟩:=h (K+1) (Nat.succ_pos _)
  refine ⟨max N M,fun k hk hk' n hn=>?_⟩
  rcases hk'.eq_or_lt with rfl|hlt
  ·exact hM n ((le_max_right _ _).trans hn)
  exact hN k hk (by omega) n ((le_max_left _ _).trans hn)
lemma bO.extension (b:bO d Z J M r δ) (hz:0< Z) (K:ℕ):
  ∃ N:ℕ,∀ (V I:Type) [Fintype V] [Fintype I] [Nonempty I],
  ∀ (H:SimpleGraph V) [DecidableRel H.Adj] (R:SimpleGraph I) (m:ℕ),
  N≤ Fintype.card V→ Fintype.card I≤ K→
  H.maxDegree≤ d→ Fintype.card V≤ Z*(Kb.aC d H).card→
  bb d (Fintype.card I) m δ→(∀i T,ae R i T≤ m)→
  ∀ (S:Finset V) (f:V→ I),M*S.card≤ Fintype.card V→
  bH H R (a4 H S) f→
  (∀i,(aA (a4 H S) f {i}:ℝ)≤(Fintype.card V:ℝ)/(4*Fintype.card I))→
  ∃ g,bH H R (Finset.univ \ S) g∧(∀x∈ a4 H S,g x=f x)∧
   ∀ i,(aA (Finset.univ \ S) g {i}:ℝ)≤
    ((Fintype.card V - S.card:ℕ):ℝ)/Fintype.card I+bR K d r:=by
 obtain ⟨N,hN⟩:=qy K b.gO
 refine ⟨N,?_⟩
 intro V I _ _ _ H _ R m hn hk hd hf c hm S f hs ha hu
 obtain ⟨e,hw⟩:=hN _ Fintype.card_pos hk _ hn _ hs
 obtain ⟨P,hp,hP⟩:=xl hd (b.pp hs hf hz)
 obtain ⟨Y,key,hy⟩:=hP.xt hd
 have h:a3 H S (a4 H S) P Y
   (Finset.univ \ (ao H S 1∪Y)) key d:=⟨hy,rfl,rfl⟩
 rw [← hp] at hw
 obtain ⟨g,hg,hg',h7⟩:=h.gN hd c hm ha hu hw
 refine ⟨g,hg,hg',fun i=>(h7 i).trans (add_le_add le_rfl (Nat.cast_le.mpr ?_))⟩
 exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk 2)
end Kb

-- Regular partitions and the near-spanning embedding.
namespace Ks.al
open Finpartition
variable {W I:Type} [Fintype W] [Fintype I]
 {G:SimpleGraph W} [DecidableRel G.Adj] {P:Finpartition (Finset.univ:Finset W)}
 {A B S T:Finset W} {n k m c K L:ℕ} {ε η α p:ℝ}
def gQ (P:Finpartition (Finset.univ:Finset W)) (G:SimpleGraph W)
  [DecidableRel G.Adj] (ε:ℝ) (A:Finset W):=
 ((P.nonUniforms G ε).filter fun e=> e.1=A).card
def cy (P:Finpartition (Finset.univ:Finset W)) (G:SimpleGraph W)
  [DecidableRel G.Adj] (ε α:ℝ):=
 P.parts.filter fun A=>(gQ P G ε A:ℝ)≤α*P.parts.card
lemma pP (P:Finpartition (Finset.univ:Finset W)) (G:SimpleGraph W)
  [DecidableRel G.Adj] (ε:ℝ):
  ∑ A∈ P.parts,gQ P G ε A=(P.nonUniforms G ε).card:=by
 unfold gQ
 rw [Finset.sum_card_fiberwise_eq_card_filter _ _ Prod.fst]
 congr 1
 exact Finset.filter_true_of_mem fun e he=>(P.mk_mem_nonUniforms G |>.mp he).1
lemma w3 (hP:P.IsUniform G ε) (hp:0< P.parts.card)
  (hε:0<ε) (hα:0<α) (h:ε≤α^2):
  ((P.parts \ cy P G ε α).card:ℝ)≤α*P.parts.card:=by
 let U:=P.parts \ cy P G ε α
 have hu (A) (ha:A∈ U):α*P.parts.card≤(gQ P G ε A:ℝ):=by
  rcases Finset.mem_sdiff.mp ha with ⟨hm,hn⟩
  exact le_of_not_ge fun he=> hn (Finset.mem_filter.mpr ⟨hm,he⟩)
 have hs:=(Finset.sum_le_sum hu).trans
  (Finset.sum_le_sum_of_subset_of_nonneg (show U⊆P.parts from Finset.sdiff_subset)
   (fun _ _ _=> Nat.cast_nonneg _))
 rw [Finset.sum_const,nsmul_eq_mul,← Nat.cast_sum,pP] at hs
 apply le_of_mul_le_mul_right _ (show 0<α*(P.parts.card:ℝ) by positivity)
 apply (hs.trans hP).trans
 have hle:((P.parts.card*(P.parts.card-1):ℕ):ℝ)≤(P.parts.card:ℝ)^2:=by
  exact_mod_cast (show P.parts.card*(P.parts.card-1)≤ P.parts.card^2 by
   rw [sq];exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
 exact (mul_le_mul hle h hε.le (sq_nonneg _)).trans_eq (by ring)
lemma lg (hP:P.IsUniform G ε) (hp:0< P.parts.card)
  (hε:0<ε) (hα:0<α) (hα':α≤1/4) (h:ε≤α^2):
  P.parts.card≤2*(cy P G ε α).card∧
  (P.parts.card:ℝ)≤(1+2*α)*(cy P G ε α).card:=by
 have hs:=w3 hP hp hε hα h
 have he:=Finset.card_sdiff_add_card_eq_card
  (show cy P G ε α⊆P.parts from Finset.filter_subset _ _)
 let Q:=cy P G ε α
 have hl:((P.parts \ Q).card:ℝ)+Q.card=P.parts.card:=by exact_mod_cast he
 have hq:(P.parts.card:ℝ)≤2*Q.card:=by
  change ((P.parts \ Q).card:ℝ)≤α*P.parts.card at hs
  linarith only [hs,hl,mul_le_mul_of_nonneg_right hα' (Nat.cast_nonneg (α:=ℝ) P.parts.card),
   Nat.cast_nonneg (α:=ℝ) P.parts.card]
 refine ⟨by exact_mod_cast hq,?_⟩
 unfold Q at hl hq
 linarith only [hs,hl,mul_le_mul_of_nonneg_left hq hα.le]
def e7 (G:SimpleGraph W) [DecidableRel G.Adj] (B:I→ Finset W) (ε:ℝ) (i:I):=
 Finset.univ.filter fun j=> i≠j∧¬G.IsUniform ε (B i) (B j)
omit [Fintype W] in
lemma nM {B:I→ Finset W} {i j:I}:
  j∈ e7 G B ε i↔i≠j∧¬G.IsUniform ε (B i) (B j):=by
 rw [e7,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
lemma px (hle:ε≤η)
  (i:↥(cy P G ε α)):
  ((e7 G (fun j:↥(cy P G ε α)=> j.val) η i).card:ℝ)≤α*P.parts.card:=by
 have hi:=Finset.mem_filter.mp i.property
 apply le_trans _ hi.2
 rw [Nat.cast_le]
 apply Finset.card_le_card_of_injOn (fun j=>(i.val,j.val))
 ·intro j hj
  obtain ⟨hne,hb⟩:=nM.mp hj
  apply Finset.mem_filter.mpr
  refine ⟨(P.mk_mem_nonUniforms G).mpr ⟨hi.1,(Finset.mem_filter.mp j.property).1,
   fun h=> hne (Subtype.ext h),fun h=> hb (h.mono hle)⟩,rfl⟩
 intro j _ l _ he
 exact Subtype.ext (congrArg Prod.snd he)
end Ks.al
namespace Ks.al
open Finpartition
variable {W I:Type} [Fintype W] [Fintype I]
 {G:SimpleGraph W} [DecidableRel G.Adj] {P:Finpartition (Finset.univ:Finset W)}
 {A B S T:Finset W} {n k m c K L:ℕ} {ε η α p:ℝ}
structure bP (G:SimpleGraph W) [DecidableRel G.Adj] (B:I→ Finset W)
  (c:ℕ) (ε η:ℝ):Prop where
 pos:0< c
 disjoint:∀ i j,i≠j→ Disjoint (B i) (B j)
 size:∀ i,c≤(B i).card∧(B i).card≤ c+1
 bh:(Fintype.card W:ℝ)≤(1+η)*Fintype.card I*c
 row:∀ i,((e7 G B ε i).card:ℝ)≤η*Fintype.card I
lemma pN (hα:0<α) (hα':α≤1/4) (hη:4*α≤η)
  (hc:1≤α*c) (hm:(m:ℝ)≤(1+2*α)*k) (hn:n≤ m*(c+1)):
  (n:ℝ)≤(1+η)*k*c:=by
 have h₁:(c:ℝ)+1≤(1+α)*c:=by linarith
 have h₂:(1+2*α)*(1+α)≤1+η:=by
  linarith only [hη,hα,mul_le_mul_of_nonneg_right hα' hα.le]
 calc
  (n:ℝ)≤ m*((c:ℝ)+1):=by exact_mod_cast hn
  _≤((1+2*α)*k)*((1+α)*c):=mul_le_mul hm h₁ (by positivity) (by positivity)
  _≤_:=by linarith only [mul_le_mul_of_nonneg_right h₂ (show 0≤(k:ℝ)*c by positivity)]
lemma py (hP:P.IsUniform G ε) (hq:P.IsEquipartition)
  (hp:0< P.parts.card)
  (hε:0<ε) (hα:0<α) (hα':α≤1/4) (h:ε≤α^2)
  (hη:4*α≤η) (hle:ε≤ p) (hc:c=Fintype.card W/P.parts.card)
  (h₁:0< c) (h₂:1≤α*c):
  bP G (fun i:↥(cy P G ε α)=> i.val) c p η:=by
 obtain ⟨ht,ht'⟩:=lg hP hp hε hα hα' h
 refine ⟨h₁,fun i j hne=> P.disjoint (Finset.mem_filter.mp i.property).1
  (Finset.mem_filter.mp j.property).1 (fun he=> hne (Subtype.ext he)),?_,?_,?_⟩
 ·intro i
  have ha:=hq.card_parts_eq_average (Finset.mem_filter.mp i.property).1
  rw [Finset.card_univ,← hc] at ha
  omega
 ·rw [Fintype.card_coe]
  apply pN hα hα' hη h₂ ht'
  rw [hc]
  exact (Nat.lt_mul_div_succ _ hp).le
 intro i
 apply (px hle i).trans
 rw [Fintype.card_coe]
 have hj:(P.parts.card:ℝ)≤2*(cy P G ε α).card:=by exact_mod_cast ht
 linarith only [mul_le_mul_of_nonneg_left hj hα.le,mul_le_mul_of_nonneg_right
  (show 2*α≤η by linarith) (Nat.cast_nonneg (α:=ℝ) (cy P G ε α).card)]
end Ks.al
namespace Ks.al
open Finpartition
variable {W I:Type}
 {G:SimpleGraph W} [DecidableRel G.Adj] {U:I→ Finset W}
 {A B S T:Finset W} {n k m c K L:ℕ} {ε η α p:ℝ}
def a5 (G:SimpleGraph W) [DecidableRel G.Adj] (A B:Finset W):ℝ:=
 (G.edgeDensity A B:ℝ)
lemma pY (G:SimpleGraph W) [DecidableRel G.Adj] (A B:Finset W):
  a5 G A B=a5 G B A:=by
 rw [a5,a5,G.edgeDensity_comm]
lemma jb (G:SimpleGraph W) [DecidableRel G.Adj] (A B:Finset W):
  a5 G A B∈ Set.Icc (0:ℝ) 1:=by
 unfold a5
 exact ⟨by exact_mod_cast G.edgeDensity_nonneg A B,by exact_mod_cast G.edgeDensity_le_one A B⟩
lemma m3 (G:SimpleGraph W) [DecidableRel G.Adj] (A B:Finset W):
  ∑ x∈ A,(aq G x B:ℝ)=a5 G A B*A.card*B.card:=by
 have hh:∑ x∈ A,aq G x B=(G.interedges A B).card:=by
  simp only [aq,Finset.card_filter,SimpleGraph.interedges_def,Finset.sum_product]
 rw [← Nat.cast_sum,hh,a5,G.edgeDensity_def]
 push_cast
 rcases A.eq_empty_or_nonempty with rfl|ha
 ·simp
 rcases B.eq_empty_or_nonempty with rfl|hb
 ·simp [SimpleGraph.interedges_def]
 rw [mul_assoc,div_mul_cancel₀ _ (mul_ne_zero
  (Nat.cast_ne_zero.mpr ha.card_pos.ne') (Nat.cast_ne_zero.mpr hb.card_pos.ne'))]
lemma vO (G:SimpleGraph W) [DecidableRel G.Adj] (A B:Finset W):
  ∑ x∈ A,(ae G x B:ℝ)=(1-a5 G A B)*A.card*B.card:=by
 have h:=Finset.sum_congr (s₁:=A) rfl (fun x _=>
  show (aq G x B:ℝ)+ae G x B=B.card by exact_mod_cast bj G x B)
 rw [Finset.sum_add_distrib,m3,Finset.sum_const,nsmul_eq_mul] at h
 linarith only [h]
lemma vN (G:SimpleGraph W) [DecidableRel G.Adj]
  (hd:∀ i j,i≠j→ Disjoint (U i) (U j)) (B:Finset I) (x:W):
  ∑ i∈ B,(ae G x (U i):ℝ)=ae G x (B.biUnion U):=by
 rw [← Nat.cast_sum]
 apply congrArg Nat.cast
 simp only [ae,Finset.card_filter]
 exact (Finset.sum_biUnion (show (B:Set I).PairwiseDisjoint U from
  fun i _ j _ h=> hd i j h)).symm
end Ks.al
namespace Ks.al
open Finpartition
variable {W I:Type} [Fintype W] [Fintype I]
 {G:SimpleGraph W} [DecidableRel G.Adj] {P:Finpartition (Finset.univ:Finset W)}
 {A B S T:Finset W} {n k m c K L:ℕ} {ε η α p:ℝ}
lemma bP.total {U:I→ Finset W} (s:bP G U c ε η):
  Fintype.card I*c≤ Fintype.card W:=by
 have hd:((Finset.univ:Finset I):Set I).PairwiseDisjoint U:=
  fun _ _ _ _ h=> s.disjoint _ _ h
 have hh:=Finset.card_le_univ (Finset.univ.biUnion U)
 rw [Finset.card_biUnion hd] at hh
 exact le_trans (by simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul] using
                       Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(s.size i).1)) hh
lemma vr (hε:0<ε) (hη:0<η) (L:ℕ):
  ∃ K:ℕ,∀ C:ℕ,∃ N:ℕ,∀ (W:Type) [Fintype W],
  ∀ (G:SimpleGraph W) [DecidableRel G.Adj],N≤ Fintype.card W→
   ∃ (I:Type) (_:Fintype I) (_:Nonempty I) (U:I→ Finset W) (c:ℕ),
    L≤ Fintype.card I∧Fintype.card I≤ K∧C≤ c∧bP G U c ε η:=by
 let α:=min (η/4) (1/4)
 let β:=min ε (α^2)
 have hα:0<α:=by unfold α;positivity
 have hβ:0<β:=by unfold β;positivity
 have hα':α≤1/4:=min_le_right _ _
 have h₁:4*α≤η:=by linarith only [show α≤η/4 from min_le_left _ _]
 let K:=SzemerediRegularity.bound β (2*L+1)
 obtain ⟨D,hD⟩:=exists_nat_ge (1/α)
 refine ⟨K,fun C=>⟨2*L+1+(C+D+1)*K,?_⟩⟩
 intro W _ G _ hn
 obtain ⟨P,hP,hl,hu,hq⟩:=szemeredi_regularity G hβ
  (show 2*L+1≤ Fintype.card W by omega)
 change P.parts.card≤ K at hu
 let c:=Fintype.card W/P.parts.card
 have hp:0< P.parts.card:=by omega
 have hc:C+D+1≤ c:=(Nat.le_div_iff_mul_le hp).mpr
  ((Nat.mul_le_mul_left _ hu).trans (by omega))
 have h₂:1≤α*c:=by
  rw [mul_comm,← div_le_iff₀ hα]
  exact hD.trans (Nat.cast_le.mpr (by omega))
 let Q:=cy P G β α
 have ht:P.parts.card≤2*Q.card:=
  (lg hq hp hβ hα hα' (min_le_right _ _)).1
 have he:Q.card≤ K:=(Finset.card_filter_le _ _).trans hu
 have hi:Nonempty (↥Q):=Fintype.card_pos_iff.mp (by rw [Fintype.card_coe];omega)
 refine ⟨↥Q,inferInstance,hi,Subtype.val,c,?_,?_,by omega,?_⟩
 ·rw [Fintype.card_coe];omega
 ·rwa [Fintype.card_coe]
 exact py hq hP hp hβ hα hα' (min_le_right _ _) h₁ (min_le_left _ _) rfl
  (by omega) h₂
end Ks.al
namespace Ks.al
open Finpartition
variable {W I:Type}
 {G:SimpleGraph W} [DecidableRel G.Adj] {U:I→ Finset W}
 {A B S T:Finset W} {n k m c K L:ℕ} {ε η α p:ℝ}
variable [Fintype W] [Fintype I] {i j:I} {b:ℝ}
def d7 (G:SimpleGraph W) [DecidableRel G.Adj] (U:I→ Finset W)
  (ε p:ℝ):SimpleGraph I where
 Adj i j:=i≠j∧G.IsUniform ε (U i) (U j)∧p≤ a5 G (U i) (U j)
 symm:=⟨fun _ _ h=>⟨h.1.symm,h.2.1.symm,h.2.2.trans_eq (pY G _ _)⟩⟩
 loopless:=⟨fun _ h=> h.1 rfl⟩
lemma bP.xF (s:bP G U c ε η) (hp:p≤1)
  (hb:∀ x B,(ae G x B:ℝ)≤ b) (i:I) (J:Finset I)
  (hs:∀ j∈ J,a5 G (U i) (U j)< p):
  (J.card:ℝ)*((1-p)*c)≤ b:=by
 have hn:0<((U i).card:ℝ):=by exact_mod_cast s.pos.trans_le (s.size i).1
 apply le_of_mul_le_mul_right _ hn
 have h (j) (hj:j∈ J):
   (1-p)*c*((U i).card:ℝ)≤∑ x∈ U i,(ae G x (U j):ℝ):=by
  rw [vO,mul_right_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (sub_le_sub_left (hs j hj).le _) hn.le)
   (Nat.cast_le.mpr (s.size j).1) (Nat.cast_nonneg _)
   (mul_nonneg (sub_nonneg.mpr ((hs j hj).le.trans hp)) hn.le)
 have hh:=Finset.sum_le_sum h
 rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,Finset.sum_comm] at hh
 apply hh.trans
 simp_rw [vN G s.disjoint]
 exact (Finset.sum_le_sum (s:=U i) (fun x _=> hb x _)).trans_eq
  (by rw [Finset.sum_const,nsmul_eq_mul,mul_comm])
lemma bP.wY (s:bP G U c ε η) (hp:p≤1)
  (hb:∀ x B,(ae G x B:ℝ)≤ b) (i:I) (J:Finset I):
  ((ae (d7 G U ε p) i J:ℝ) - 1 - η*Fintype.card I)*((1-p)*c)≤ b:=by
 let L:=J.filter fun j=> a5 G (U i) (U j)< p
 have ht:(J.filter fun j=>¬ (d7 G U ε p).Adj i j)⊆
   {i}∪e7 G U ε i∪L:=by
  intro j hj
  obtain ⟨hj,he⟩:=Finset.mem_filter.mp hj
  by_cases h:a5 G (U i) (U j)< p
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj,h⟩)
  apply Finset.mem_union_left
  by_cases e:i=j
  ·exact Finset.mem_union_left _ (Finset.mem_singleton.mpr e.symm)
  exact Finset.mem_union_right _ (nM.mpr
   ⟨e,fun h'=> he ⟨e,h',le_of_not_gt h⟩⟩)
 have ha:=(Finset.card_le_card ht).trans ((Finset.card_union_le _ _).trans
  (Nat.add_le_add_right (Finset.card_union_le _ _) _))
 rw [Finset.card_singleton] at ha
 have hl:(ae (d7 G U ε p) i J:ℝ)≤1+((e7 G U ε i).card:ℝ)+L.card:=
  by exact_mod_cast ha
 have hb':=s.xF hp hb i L (fun _ h=>(Finset.mem_filter.mp h).2)
 exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [hl,s.row i])
  (mul_nonneg (sub_nonneg.mpr hp) (Nat.cast_nonneg _))) hb'
end Ks.al
namespace Ks.al
open Finpartition
variable {W I:Type}
 {G:SimpleGraph W} [DecidableRel G.Adj] {U:I→ Finset W}
 {A B S T:Finset W} {n k m c K L:ℕ} {ε η α p:ℝ}
def bI (G:SimpleGraph W) [DecidableRel G.Adj] (a:ℝ) (T:Finset W) (x:W):=
 (aq G x T:ℝ) - a*T.card
lemma pZ (G:SimpleGraph W) [DecidableRel G.Adj] (a:ℝ) (S T:Finset W):
  ∑ x∈ S,bI G a T x=(a5 G S T-a)*S.card*T.card:=by
 simp only [bI,Finset.sum_sub_distrib,m3,Finset.sum_const,nsmul_eq_mul]
 ring
lemma op (h:G.IsUniform ε A B) (hs:S⊆A) (ht:T⊆B):
  |∑x∈ S,bI G (a5 G A B) T x|≤ε*A.card*B.card:=by
 rw [pZ,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) S.card),
  abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) T.card)]
 have hs':(S.card:ℝ)≤ A.card:=Nat.cast_le.mpr (Finset.card_le_card hs)
 have ht':(T.card:ℝ)≤ B.card:=Nat.cast_le.mpr (Finset.card_le_card ht)
 have hε:=h.pos
 have hu:|a5 G S T - a5 G A B|≤1:=by
  obtain ⟨h₁,h₂⟩:=jb G S T
  obtain ⟨h₃,h₄⟩:=jb G A B
  rw [abs_le]
  constructor<;> linarith
 rcases le_total (A.card*ε) (S.card:ℝ) with h₁|h₁
 ·rcases le_total (B.card*ε) (T.card:ℝ) with h₂|h₂
  ·have h₃:|a5 G S T - a5 G A B|≤ε:=(h hs ht h₁ h₂).le
   gcongr
  calc
   _≤1*(A.card:ℝ)*(B.card*ε):=by gcongr
   _=_:=by ring
 calc
  _≤1*(A.card*ε)*(B.card:ℝ):=by gcongr
  _=_:=by ring
lemma x1 (h:G.IsUniform ε A B) (ht:T⊆B):
  ∑ x∈ A,|bI G (a5 G A B) T x|≤2*ε*A.card*B.card:=by
 let f:=bI G (a5 G A B) T
 let S:=A.filter fun x=>0≤ f x
 have hs:S⊆A:=Finset.filter_subset _ _
 have hp:=(abs_le.mp (op h hs ht)).2
 have hn:=(abs_le.mp (op h (show A \ S⊆A from Finset.sdiff_subset) ht)).1
 have e₁:∑ x∈ S,|f x|=∑ x∈ S,f x:=
  Finset.sum_congr rfl fun x hx=> abs_of_nonneg (Finset.mem_filter.mp hx).2
 have e₂:∑ x∈ A \ S,|f x|=-(∑x∈ A \ S,f x):=by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x hx=> abs_of_nonpos (le_of_not_ge ?_)
  exact fun hu=>(Finset.mem_sdiff.mp hx).2
   (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1,hu⟩)
 change∑x∈ A,|f x|≤_
 rw [← Finset.sum_sdiff hs,e₁,e₂]
 unfold f
 linarith only [hp,hn]
end Ks.al
namespace Kb
open aD al
variable {V W I:Type} [Fintype V] [Fintype W] [Fintype I]
 {H:SimpleGraph V} [DecidableRel H.Adj] {G:SimpleGraph W} [DecidableRel G.Adj]
 {R:SimpleGraph I} {U:I→ Finset W}
 {X S A D:Finset V} {i:I} {x y z:V}
 {d n m k c a r t M K J Z:ℕ} {δ ε η p e γ:ℝ} {f:V→ I}
structure e4 (d:ℕ) (δ p:ℝ):Prop where
 degree:0< d
 delta:0<δ
 tiny:δ≤1/2
 pos:0< p
 small:p≤1/4
 eX:6*((d:ℝ)+1)^2*p≤δ
def en (d k:ℕ) (p:ℝ):=
 ⌈(1+5*((d:ℝ)+1)*p)*k/((d:ℝ)+1)⌉₊
lemma wZ (hd:0< d) (hδ:0<δ) (ht:δ≤1/2):
  ∃ p,e4 d δ p:=by
 let p:=min (1/4:ℝ) (δ/(6*((d:ℝ)+1)^2))
 refine ⟨p,hd,hδ,ht,by unfold p;positivity,min_le_left _ _,?_⟩
 rw [mul_comm,← le_div_iff₀ (by positivity)]
 exact min_le_right _ _
lemma li (d k:ℕ) (p:ℝ):
  (1+5*((d:ℝ)+1)*p)*k≤((d:ℝ)+1)*en d k p:=by
 rw [mul_comm ((d:ℝ)+1) (en d k p:ℝ),← div_le_iff₀ (by positivity)]
 exact Nat.le_ceil _
lemma e4.range (h:e4 d δ p) (hk:1≤ p*k):
  bb d k (en d k p) δ:=by
 let u:=en d k p
 have hp:=h.pos
 have hu:(k:ℝ)≤((d:ℝ)+1)*u:=
  (le_mul_of_one_le_left (Nat.cast_nonneg _) (le_add_of_nonneg_right
   (show 0≤5*((d:ℝ)+1)*p by positivity))).trans (li _ _ _)
 have hl:k≤(d+1)*u:=by exact_mod_cast hu
 have hb:0< u:=by
  by_contra! e
  rw [show u=0 by omega,mul_zero] at hl
  rw [show k=0 by omega,Nat.cast_zero,mul_zero] at hk
  exact absurd hk (by norm_num)
 refine ⟨h.degree,hb,hl,h.delta,h.tiny,?_⟩
 have he:(u:ℝ)<(1+5*((d:ℝ)+1)*p)*k/((d:ℝ)+1)+1:=
  Nat.ceil_lt_add_one (by positivity)
 have hx:=(lt_div_iff₀ (show 0<(d:ℝ)+1 by positivity)).mp (sub_lt_iff_lt_add.mpr he)
 change ((d:ℝ)+1)*u≤ k+δ*u
 linarith only [hx,mul_le_mul_of_nonneg_left hk (show 0≤(d:ℝ)+1 by positivity),
  mul_le_mul_of_nonneg_left hu (show 0≤6*((d:ℝ)+1)*p by positivity),
  mul_le_mul_of_nonneg_right h.eX (Nat.cast_nonneg (α:=ℝ) u)]
end Kb
namespace Kb
open aD al
variable {V W I:Type} [Fintype V] [Fintype W] [Fintype I]
 {H:SimpleGraph V} [DecidableRel H.Adj] {G:SimpleGraph W} [DecidableRel G.Adj]
 {R:SimpleGraph I} {U:I→ Finset W}
 {X S A D:Finset V} {i:I} {x y z:V}
 {d n m k c a r t M K J Z:ℕ} {δ ε η p e γ:ℝ} {f:V→ I}
def b5 (d n:ℕ):=(n+1)/(d+1)
structure dq (n d k c:ℕ) (δ p:ℝ):Prop extends e4 d δ p where
 many:1≤ p*k
 d1:0< c
 bh:(n:ℝ)+1≤(1+p)*k*c
lemma dq.e9 (h:dq n d k c δ p)
  {z:ℕ} {b:ℝ} (hb:b≤ a*(2*p*k))
  (hc:((z:ℝ)-b)*((1-p)*c)≤ a*(b5 d n:ℝ)):
  z≤ a*en d k p:=by
 have hp:=h.pos
 have hr:0<1-p:=by linarith only [h.small]
 have hl:=h.d1
 have hm:((d:ℝ)+1)*b5 d n≤(n:ℝ)+1:=by
  exact_mod_cast (Nat.mul_div_le (n+1) (d+1))
 have hu:1+p≤(1+3*p)*(1-p):=by
  linarith only [hp,mul_le_mul_of_nonneg_right h.small hp.le]
 have h₁:((d:ℝ)+1)*((z:ℝ)-b)≤ a*((1+3*p)*k):=by
  apply le_of_mul_le_mul_right _ (show 0<(1-p)*c by positivity)
  linarith only [mul_le_mul_of_nonneg_left hc (show 0≤(d:ℝ)+1 by positivity),
   mul_le_mul_of_nonneg_left (hm.trans h.bh) (Nat.cast_nonneg (α:=ℝ) a),
   mul_le_mul_of_nonneg_right hu (show 0≤(a:ℝ)*k*c by positivity)]
 rw [← Nat.cast_le (α:=ℝ),Nat.cast_mul]
 apply le_of_mul_le_mul_left _ (show 0<(d:ℝ)+1 by positivity)
 linarith only [h₁,mul_le_mul_of_nonneg_left hb (show 0≤(d:ℝ)+1 by positivity),
  mul_le_mul_of_nonneg_left (li d k p) (Nat.cast_nonneg (α:=ℝ) a),
  show 0≤(a:ℝ)*d*p*k by positivity]
lemma dq.cc (h:dq n d (Fintype.card I) c δ p)
  (s:al.bP G U c ε η) (hη:η≤ p)
  (hg:∀ x B,ae G x B≤ b5 d n) (i:I) (T:Finset I):
  ae (d7 G U ε p) i T≤ en d (Fintype.card I) p:=by
 have hh:=s.wY (show p≤1 by linarith only [h.small])
  (b:=(b5 d n:ℝ)) (fun x B=> Nat.cast_le.mpr (hg x B)) i T
 rw [sub_sub] at hh
 have hs:=h.e9 (a:=1) (b:=1+η*Fintype.card I)
  (z:=ae (d7 G U ε p) i T)
  (by
   rw [Nat.cast_one]
   linarith only [h.many,mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))]) (by simpa only [Nat.cast_one,one_mul] using hh)
 simpa only [one_mul] using hs
end Kb
namespace Kb
open aD al
variable {V W I:Type} [Fintype V] [Fintype W] [Fintype I]
 {H:SimpleGraph V} [DecidableRel H.Adj] {G:SimpleGraph W} [DecidableRel G.Adj]
 {R:SimpleGraph I} {U:I→ Finset W}
 {X S A D:Finset V} {i:I} {x y z:V}
 {d n m k c a r t M K J Z:ℕ} {δ ε η p e γ:ℝ} {f:V→ I}
variable {L:V→ Finset W} {B:Finset W} {C:Finset I}
def eZ (H:SimpleGraph V) [DecidableRel H.Adj] (S:Finset V)
  (L:V→ Finset W) (d n:ℕ):Prop:=
 ∀ x∈ a4 H S,(Finset.univ \ L x).card≤(H.neighborFinset x∩S).card*b5 d n
def gv (U:I→ Finset W) (B:Finset W) (c:ℕ) (p:ℝ):=
 Finset.univ.filter fun i=>((U i∩B).card:ℝ)< p*c
lemma wv (s:al.bP G U c ε η) (i:I) (hi:i∈ gv U B c p):
  (1-p)*c≤((U i \ B).card:ℝ):=by
 have ht:=(Finset.mem_filter.mp hi).2
 have hh:=Finset.card_sdiff_add_card_inter (U i) B
 have he:((U i \ B).card:ℝ)+((U i∩B).card:ℝ)=(U i).card:=
  by exact_mod_cast hh
 linarith only [he,ht,Nat.cast_le (α:=ℝ) |>.mpr (s.size i).1]
lemma dq.wu (h:dq n d (Fintype.card I) c δ p)
  (s:al.bP G U c ε η) (hb:(Finset.univ \ B).card≤ a*b5 d n):
  (gv U B c p).card≤ a*en d (Fintype.card I) p:=by
 have hp:=h.pos
 apply h.e9 (b:=0) (by positivity)
 rw [sub_zero]
 let T:=gv U B c p
 have hs:T.biUnion (fun i=> U i \ B)⊆Finset.univ \ B:=by
  intro x hx
  obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp hx
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hi).2⟩
 have hd:(T:Set I).PairwiseDisjoint (fun i=> U i \ B):=
  fun _ _ _ _ hne=>(s.disjoint _ _ hne).mono Finset.sdiff_subset Finset.sdiff_subset
 have hh:=(Finset.card_le_card hs).trans hb
 rw [Finset.card_biUnion hd] at hh
 have ht:=Finset.sum_le_sum (s:=T) (fun i hi=> wv s i hi)
 rw [Finset.sum_const,nsmul_eq_mul,← Nat.cast_sum] at ht
 exact ht.trans (by exact_mod_cast hh)
omit [Fintype W] in
lemma pe (hi:i∉gv U B c p):p*c≤((U i∩B).card:ℝ):=
 le_of_not_gt fun h=> hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
end Kb
namespace Kb
open aD al
variable {V W I:Type} [Fintype V] [Fintype W] [Fintype I]
 {H:SimpleGraph V} [DecidableRel H.Adj] {G:SimpleGraph W} [DecidableRel G.Adj]
 {R:SimpleGraph I} {U:I→ Finset W}
 {X S A D:Finset V} {i:I} {x y z:V}
 {d n m k c a r t M K J Z:ℕ} {δ ε η p e γ:ℝ} {f:V→ I}
variable {L:V→ Finset W} {B:Finset W} {C:Finset I}
lemma bb.ci (h:bb d k m δ) (ht:k≤ t+d*m):
  k≤2*(d+1)*t:=by
 have hr:2*(d*m)+m≤2*k:=by
  exact_mod_cast (show 2*((d:ℝ)*m)+m≤2*k by linarith only [h.aP])
 apply h.upper.trans
 rw [mul_comm 2,mul_assoc]
 exact Nat.mul_le_mul_left _ (by omega)
omit [Fintype V] in
lemma vo (b:bb d (Fintype.card I) m δ)
  (ht:Fintype.card I≤ C.card+d*m) (f:V→ I)
  (ha:4*((d:ℝ)+1)*X.card≤γ*Fintype.card I*c)
  (hc:2≤γ*c):
  ∃ i∈ C,(aA X f {i}:ℝ)+1≤γ*c:=by
 have hl:Finset.Nonempty C:=Finset.card_pos.mp (by have:=b.d1;omega)
 have h₁:(Fintype.card I:ℝ)≤2*((d:ℝ)+1)*C.card:=by exact_mod_cast b.ci ht
 have he:(X.card:ℝ)≤ C.card*(γ*c-1):=by
  apply le_of_mul_le_mul_left _ (show 0<4*((d:ℝ)+1) by positivity)
  linarith only [ha,mul_le_mul_of_nonneg_right h₁ (by linarith only [hc]:0≤γ*c),
   mul_le_mul_of_nonneg_right hc (show 0≤2*((d:ℝ)+1)*C.card by positivity)]
 have hh:∑ i∈ C,(aA X f {i}:ℝ)≤∑ _i∈ C,(γ*c-1):=by
  rw [kP,Finset.sum_const,nsmul_eq_mul]
  exact (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans he
 obtain ⟨i,hi,hh⟩:=Finset.exists_le_of_sum_le hl hh
 exact ⟨i,hi,by linarith only [hh]⟩
omit [Fintype W] in
lemma oN (hd:H.maxDegree≤ d) (ha:Disjoint S X)
  (hu:C.card≤(H.neighborFinset x∩S).card*m)
  (hm:∀ i T,ae R i T≤ m) (f:V→ I):
  Fintype.card I≤
   (aM R ((H.neighborFinset x∩X).image f) (Finset.univ \ C)).card+d*m:=by
 have hh:=cz R (S:=Finset.univ \ C)
  (U:=(H.neighborFinset x∩X).image f) (fun i _=> hm i _)
 have hg:(H.neighborFinset x∩S).card+(H.neighborFinset x∩X).card≤ d:=by
  rw [← Finset.card_union_of_disjoint (ha.mono Finset.inter_subset_right
   Finset.inter_subset_right)]
  exact (Finset.card_le_card (Finset.union_subset Finset.inter_subset_left
   Finset.inter_subset_left)).trans ((H.degree_le_maxDegree _).trans hd)
 have ht:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
 rw [Finset.card_univ] at ht
 have he:=Nat.mul_le_mul_right m hg
 rw [add_mul] at he
 have hle:=Nat.mul_le_mul_right m (Finset.card_image_le (s:=H.neighborFinset x∩X) (f:=f))
 omega
end Kb
namespace Kb
open aD al
variable {V W I:Type} [Fintype V] [Fintype W] [Fintype I]
 {H:SimpleGraph V} [DecidableRel H.Adj] {G:SimpleGraph W} [DecidableRel G.Adj]
 {R:SimpleGraph I} {U:I→ Finset W}
 {X S A D:Finset V} {i:I} {x y z:V}
 {d n m k c a r t M K J Z:ℕ} {δ ε η p e γ:ℝ} {f:V→ I}
variable {L:V→ Finset W} {B:Finset W} {C:Finset I}
omit [Fintype V] [DecidableRel H.Adj] [Fintype I] in
lemma bH.insert (h:bH H R X f) (hx:x∉X)
  (he:∀ y∈ X,H.Adj x y→ R.Adj i (f y)):
  bH H R (insert x X) (Function.update f x i):=by
 have hh:bH H R {x} (fun _=> i):=by
  intro y hy z hz e
  exact (e.ne ((Finset.mem_singleton.mp hy).trans (Finset.mem_singleton.mp hz).symm)).elim
 rw [← Finset.singleton_union]
 exact hh.fT h (fun y hy=> by simp [Finset.mem_singleton.mp hy])
  (fun y hy=> Function.update_of_ne (fun h:y=x=> hx (h ▸ hy)) _ _)
  (fun y hy=> by rw [Finset.mem_singleton.mp hy];exact he)
omit [Fintype V] [Fintype I] in
lemma ww (hx:x∉X) (f:V→ I) (i j:I):
  (aA (insert x X) (Function.update f x i) {j}:ℝ)=
   (if i=j then 1 else 0)+aA X f {j}:=by
 rw [← Finset.singleton_union,kw (f:=fun _=> i) (g:=f)
  (Finset.disjoint_singleton_left.mpr hx)
  (fun y hy=> by simp [Finset.mem_singleton.mp hy])
  (fun y hy=> Function.update_of_ne (fun h:y=x=> hx (h ▸ hy)) _ _)]
 by_cases h:i=j<;> simp [aA,h]
lemma vp [Nonempty I] (hd:H.maxDegree≤ d)
  (b:bb d (Fintype.card I) m δ) (hm:∀ i T,ae R i T≤ m)
  (bad:V→ Finset I) (hs:Disjoint S X)
  (hb:∀ x∈ X,(bad x).card≤(H.neighborFinset x∩S).card*m)
  (ha:4*((d:ℝ)+1)*X.card≤γ*Fintype.card I*c) (hc:2≤γ*c):
  ∃ f,bH H R X f∧(∀x∈ X,f x∉bad x)∧
   ∀ i,(aA X f {i}:ℝ)≤γ*c:=by
 induction X using Finset.induction_on with
 | empty=>
  refine ⟨fun _=> Classical.arbitrary I,fun _ h=>(Finset.notMem_empty _ h).elim,
   by simp,fun i=>?_⟩
  simp only [aA,Finset.filter_empty,Finset.card_empty,Nat.cast_zero]
  linarith only [hc]
 | @insert x X hx ih=>
  have h₁:=hs.mono_right (Finset.subset_insert x X)
  have h₂:=(mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr
   (Finset.card_le_card (Finset.subset_insert x X)))
   (show 0≤4*((d:ℝ)+1) by positivity)).trans ha
  obtain ⟨f,hf,hf',hl⟩:=ih h₁ (fun y hy=> hb y (Finset.mem_insert_of_mem hy)) h₂
  obtain ⟨i,hi,hi'⟩:=vo b (oN hd h₁
   (hb x (Finset.mem_insert_self _ _)) hm f) f h₂ hc
  obtain ⟨hi,hg⟩:=aT.mp hi
  refine ⟨_,hf.insert hx (i:=i) (fun y hy he=> hg _ (Finset.mem_image_of_mem _
   (Finset.mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr he,hy⟩))),?_,fun j=>?_⟩
  ·intro y hy
   rcases Finset.mem_insert.mp hy with rfl|h
   ·rw [Function.update_self];exact (Finset.mem_sdiff.mp hi).2
   rw [Function.update_of_ne (show y≠x from fun he=> hx (he ▸ h))]
   exact hf' y h
  rw [ww hx]
  split
  ·rename_i he;rw [← he,add_comm]; exact hi'
  rw [zero_add];exact hl j
end Kb
namespace Ks.al
def bl {V I:Type} (f:V→ I) (X:Finset V) (i:I):=
 X.filter fun x=> f x=i
structure iT {V W I:Type} (H:SimpleGraph V) (G:SimpleGraph W)
  [DecidableRel G.Adj] (U:I→ Finset W) (X A:Finset V) (L:V→ Finset W)
  (f:V→ I) (c:ℕ) (ε p γ ρ:ℝ):Prop where
 sub:A⊆X
 adjacent:∀ x∈ X,∀ y∈ X,H.Adj x y→(d7 G U ε p).Adj (f x) (f y)
 aP:∀ x∈ A,p*c≤((U (f x)∩L x).card:ℝ)
 a4:∀ i,((bl f A i).card:ℝ)≤γ*c
 aj:∀ i,((bl f X i).card:ℝ)≤(1+ρ)*c
variable {V I:Type} {X Y:Finset V} {f g:V→ I} {i:I} {x:V}
lemma d4:x∈ bl f X i↔x∈ X∧f x=i:=Finset.mem_filter
lemma iO (h:X⊆Y):bl f X i⊆bl f Y i:=
 Finset.filter_subset_filter _ h
lemma xe (h:∀ x∈ X,f x=g x) (i:I):bl f X i=bl g X i:=by
 ext x
 rw [d4,d4]
 by_cases hx:x∈ X
 ·rw [h _ hx]
 simp [hx]
lemma xf [Fintype I] (X:Finset V) (f:V→ I):
  ∑ i,(bl f X i).card=X.card:=by
 unfold bl
 rw [Finset.sum_card_fiberwise_eq_card_filter _ _ f]
 simp
end Ks.al
namespace Kb
open aD al
variable {V W I:Type} [Fintype V] [Fintype W] [Fintype I]
 {H:SimpleGraph V} [DecidableRel H.Adj] {G:SimpleGraph W} [DecidableRel G.Adj]
 {R:SimpleGraph I} {U:I→ Finset W}
 {X S A D:Finset V} {i:I} {x y z:V}
 {d n m k c a r t M K J Z:ℕ} {δ ε η p e γ:ℝ} {f:V→ I}
variable {L:V→ Finset W} {B:Finset W} {C:Finset I}
variable [Nonempty I] {ρ:ℝ}
omit [Fintype V] [Fintype I] [Nonempty I] in
lemma n2 (X:Finset V) (f:V→ I) (i:I):
  aA X f {i}=(bl f X i).card:=by
 simp [aA,bl]
lemma oM (s:al.bP G U c ε η) (hη:η≤ p)
  (aP:dq n d (Fintype.card I) c δ p)
  (hd:H.maxDegree≤ d) (hb:∀ x B,ae G x B≤ b5 d n)
  (hl:eZ H S L d n)
  (ha:4*((d:ℝ)+1)*(a4 H S).card≤γ*Fintype.card I*c)
  (hc:2≤γ*c):
  ∃ f,bH H (d7 G U ε p) (a4 H S) f∧
   (∀x∈ a4 H S,p*c≤((U (f x)∩L x).card:ℝ))∧
   (∀i,(aA (a4 H S) f {i}:ℝ)≤γ*c):=by
 have hs:Disjoint S (a4 H S):=
  Finset.disjoint_left.mpr fun _ h h'=>(kn.mp h').1 h
 obtain ⟨f,hf,hf',t7⟩:=vp hd (aP.range aP.many) (aP.cc s hη hb)
  (fun x=> gv U (L x) c p) hs (fun x hx=> aP.wu s (hl x hx)) ha hc
 exact ⟨f,hf,fun x hx=> pe (hf' _ hx),t7⟩
lemma oO (s:al.bP G U c ε η) (hγ:γ≤1/4)
  (hn:Fintype.card W≤ n):
  γ*c≤(n:ℝ)/(4*Fintype.card I):=by
 have hk:0<(Fintype.card I:ℝ):=Nat.cast_pos.mpr Fintype.card_pos
 rw [le_div_iff₀ (by positivity)]
 have he:(Fintype.card I:ℝ)*c≤ n:=by exact_mod_cast s.total.trans hn
 linarith only [he,mul_le_mul_of_nonneg_right hγ (show 0≤(Fintype.card I:ℝ)*c by positivity)]
lemma p3 (s:al.bP G U c ε η) {D:ℕ}
  (hd:(D:ℝ)≤η*c):
  (Fintype.card W:ℝ)/Fintype.card I+D≤(1+2*η)*c:=by
 have hk:0<(Fintype.card I:ℝ):=Nat.cast_pos.mpr Fintype.card_pos
 rw [← le_sub_iff_add_le,div_le_iff₀ hk]
 linarith only [s.bh,mul_le_mul_of_nonneg_left hd hk.le]
end Kb
namespace Kb
open aD al
variable {V W I:Type} [Fintype V] [Fintype W] [Fintype I]
 {H:SimpleGraph V} [DecidableRel H.Adj] {G:SimpleGraph W} [DecidableRel G.Adj]
 {R:SimpleGraph I} {U:I→ Finset W}
 {X S A D:Finset V} {i:I} {x y z:V}
 {d n m k c a r t M K J Z:ℕ} {δ ε η p e γ:ℝ} {f:V→ I}
variable {L:V→ Finset W} {B:Finset W} {C:Finset I}
variable [Nonempty I] {ρ:ℝ}
lemma bO.oH (b:bO d Z J M r δ) (hz:0< Z) (K:ℕ):
  ∃ N:ℕ,∀ (V W I:Type) [Fintype V] [Fintype W] [Fintype I] [Nonempty I],
   ∀ (H:SimpleGraph V) (G:SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj]
    (S:Finset V) (L:V→ Finset W) (U:I→ Finset W) (c:ℕ) (ε η p γ:ℝ),
   N≤ Fintype.card V→ Fintype.card I≤ K→
   Fintype.card W=Fintype.card V - S.card→
   H.maxDegree≤ d→ Fintype.card V≤ Z*(Kb.aC d H).card→
   M*S.card≤ Fintype.card V→
   (∀x B,ae G x B≤ b5 d (Fintype.card V))→
   eZ H S L d (Fintype.card V)→
   al.bP G U c ε η→η≤ p→γ≤1/4→
   dq (Fintype.card V) d (Fintype.card I) c δ p→
   4*((d:ℝ)+1)*(a4 H S).card≤γ*Fintype.card I*c→
   2≤γ*c→(bR K d r:ℝ)≤η*c→
   ∃ f,iT H G U (Finset.univ \ S) (a4 H S) L f c ε p γ (2*η):=by
 obtain ⟨N,hN⟩:=b.extension hz K
 refine ⟨N,?_⟩
 intro V W I _ _ _ _ H G _ _ S L U c ε η p γ hn hk hw hd hf hs hb hl s hη hγ aP ha hc he
 obtain ⟨f,hf₁,hf₂,hf₃⟩:=oM s hη aP hd hb hl ha hc
 obtain ⟨g,hg₁,hg₂,hg₃⟩:=hN V I H (d7 G U ε p) _ hn hk hd hf
  (aP.range aP.many) (aP.cc s hη hb) S f hs hf₁
  (fun i=>(hf₃ i).trans (oO s hγ (by omega)))
 refine ⟨g,fun _ hx=> Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(kn.mp hx).1⟩,
  hg₁,fun x hx=>?_,fun i=>?_,fun i=>?_⟩
 ·rw [hg₂ x hx];exact hf₂ x hx
 ·rw [xe hg₂,← n2]
  exact hf₃ i
 rw [← n2]
 apply (hg₃ i).trans
 rw [← hw]
 exact p3 s he
end Kb
namespace Kb
open aD al
variable {V W I:Type} [Fintype V] [Fintype W] [Fintype I]
 {H:SimpleGraph V} [DecidableRel H.Adj] {G:SimpleGraph W} [DecidableRel G.Adj]
 {R:SimpleGraph I} {U:I→ Finset W}
 {X S A D:Finset V} {i:I} {x y z:V}
 {d n m k c a r t M K J Z:ℕ} {δ ε η p e γ:ℝ} {f:V→ I}
variable {L:V→ Finset W} {B:Finset W} {C:Finset I}
structure ee (d M t:ℕ) (p γ:ℝ):Prop where
 gV:M≤ t
 twice:2≤ t
 aP:8≤ p*t
 cap:8*((d:ℝ)+1)*d≤γ*t
lemma u2 (d M:ℕ) (hp:0< p) (hγ:0<γ):
  ∃ t,ee d M t p γ:=by
 obtain ⟨t₁,h₁⟩:=exists_nat_ge (8/p)
 obtain ⟨t₂,h₂⟩:=exists_nat_ge (8*((d:ℝ)+1)*d/γ)
 let t:=M+2+t₁+t₂
 refine ⟨t,by unfold t;omega,by unfold t;omega,?_,?_⟩
 ·rw [mul_comm,← div_le_iff₀ hp]
  exact h₁.trans (Nat.cast_le.mpr (by unfold t;omega))
 rw [mul_comm γ,← div_le_iff₀ hγ]
 exact h₂.trans (Nat.cast_le.mpr (by unfold t;omega))
lemma ee.order (g:ee d M t p γ) (hp:0< p) (ht:p≤1/4)
  (hη:η≤ p/4) {s:ℕ} (hs:t*s≤ n) (hn:t≤ n)
  (hc:((n-s:ℕ):ℝ)≤(1+η)*k*c):
  (n:ℝ)+1≤(1+p)*k*c∧(n:ℝ)≤2*k*c:=by
 have hh:(t:ℝ)*s≤ n:=by exact_mod_cast hs
 have he:s≤ n:=(Nat.le_mul_of_pos_left s (by have:=g.twice;omega:0< t)).trans hs
 rw [Nat.cast_sub he] at hc
 have hu:8*(s:ℝ)≤ p*n:=by
  linarith only [mul_le_mul_of_nonneg_right g.aP (Nat.cast_nonneg (α:=ℝ) s),
   mul_le_mul_of_nonneg_left hh hp.le]
 have hb:=g.aP.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) hp.le)
 have hl:=mul_le_mul_of_nonneg_right hη (show 0≤(k:ℝ)*c by positivity)
 have hx:(n:ℝ)≤2*k*c:=by
  linarith only [hc,hu,hl,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) n),
   mul_le_mul_of_nonneg_right ht (show 0≤(k:ℝ)*c by positivity),
   (show 0≤(k:ℝ)*c by positivity)]
 exact ⟨by linarith only [hc,hu,hb,hl,mul_le_mul_of_nonneg_left hx hp.le],hx⟩
lemma ee.aj (g:ee d M t p γ) (hγ:0<γ) (hd:H.maxDegree≤ d)
  (hs:t*S.card≤ n) (hn:(n:ℝ)≤2*k*c):
  4*((d:ℝ)+1)*(a4 H S).card≤γ*k*c:=by
 have hh:(t:ℝ)*S.card≤ n:=by exact_mod_cast hs
 have he:((a4 H S).card:ℝ)≤ S.card*(d:ℝ):=by exact_mod_cast i0 hd S
 linarith only [mul_le_mul_of_nonneg_right g.cap (Nat.cast_nonneg (α:=ℝ) S.card),
  mul_le_mul_of_nonneg_left (hh.trans hn) hγ.le,
  mul_le_mul_of_nonneg_left he (show 0≤(d:ℝ)+1 by positivity)]
end Kb
namespace Kb
open aD al
variable {V W I:Type} [Fintype V] [Fintype W] [Fintype I]
 {H:SimpleGraph V} [DecidableRel H.Adj] {G:SimpleGraph W} [DecidableRel G.Adj]
 {R:SimpleGraph I} {U:I→ Finset W}
 {X S A D:Finset V} {i:I} {x y z:V}
 {d n m k c a r t M K J Z:ℕ} {δ ε η p e γ:ℝ} {f:V→ I}
variable {L:V→ Finset W} {B:Finset W} {C:Finset I}
lemma oI (b:bO d Z J M r δ) (hz:0< Z)
  (rate:e4 d δ p) (g:ee d M t p γ)
  (hγ:0<γ) (hγ':γ≤1/4)
  (hε:0<ε) (hη:0<η) (ht:η≤ p/4) (C:ℕ):
  ∃ N:ℕ,∀ (V W:Type) [Fintype V] [Fintype W],
   ∀ (H:SimpleGraph V) (G:SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj]
    (S:Finset V) (L:V→ Finset W),
   N≤ Fintype.card V→ Fintype.card W=Fintype.card V - S.card→
   H.maxDegree≤ d→ Fintype.card V≤ Z*(aC d H).card→
   t*S.card≤ Fintype.card V→
   (∀x B,ae G x B≤ b5 d (Fintype.card V))→
   eZ H S L d (Fintype.card V)→
   ∃ (I:Type) (_:Fintype I) (_:Nonempty I) (U:I→ Finset W) (c:ℕ) (f:V→ I),
    C≤ c∧al.bP G U c ε η∧
    iT H G U (Finset.univ \ S) (a4 H S) L f c ε p γ (2*η):=by
 obtain ⟨m,hm⟩:=exists_nat_ge (1/p)
 obtain ⟨K,hK⟩:=vr hε hη m
 obtain ⟨a,ha⟩:=b.oH hz K
 obtain ⟨c₁,hc₁⟩:=exists_nat_ge (2/γ)
 obtain ⟨c₂,hc₂⟩:=exists_nat_ge ((bR K d r:ℝ)/η)
 obtain ⟨N,hN⟩:=hK (C+c₁+c₂)
 refine ⟨a+t+2*N,?_⟩
 intro V W _ _ H G _ _ S L hn hw hd hf hs hb hl
 have hn₀:2*S.card≤ Fintype.card V:=(Nat.mul_le_mul_right _ g.twice).trans hs
 obtain ⟨I,inst,ne,U,c,hk,hk',hc,s⟩:=hN W G (by omega)
 have hk₀:1≤ p*Fintype.card I:=by
  rw [mul_comm,← div_le_iff₀ rate.pos]
  exact hm.trans (Nat.cast_le.mpr hk)
 have hx:2≤γ*c:=by
  rw [mul_comm,← div_le_iff₀ hγ]
  exact hc₁.trans (Nat.cast_le.mpr (by omega))
 have he:(bR K d r:ℝ)≤η*c:=by
  rw [mul_comm,← div_le_iff₀ hη]
  exact hc₂.trans (Nat.cast_le.mpr (by omega))
 have ga:=s.bh
 rw [hw] at ga
 obtain ⟨h₁,h₂⟩:=g.order rate.pos rate.small ht hs (by omega) ga
 have eO:dq (Fintype.card V) d (Fintype.card I) c δ p:=
  ⟨rate,hk₀,s.pos,h₁⟩
 obtain ⟨f,hf'⟩:=ha V W I H G S L U c ε η p γ (by omega) hk' hw hd hf
  ((Nat.mul_le_mul_right _ g.gV).trans hs) hb hl s (by linarith only [ht,hη]) hγ'
  eO (g.aj hγ hd hs h₂) hx he
 exact ⟨I,inst,ne,U,c,f,by omega,s,hf'⟩
end Kb
namespace Kb
open al
variable {V W:Type} [Fintype V] [Fintype W]
 {H:SimpleGraph V} [DecidableRel H.Adj] {G:SimpleGraph W} [DecidableRel G.Adj]
 {X S T:Finset V} {B:Finset W} {f:V→ W} {x y:V} {w:W}
 {d n M J Z r t a k:ℕ} {γ p ε δ η ρ:ℝ}
def fR (H:SimpleGraph V) (G:SimpleGraph W)
  (S:Finset V) (f:V→ W) (B:Finset W) (x:V):Finset ↥B:=
 Finset.univ.filter fun w=>∀ y∈ S,H.Adj x y→ G.Adj w.val (f y)
omit [Fintype W] [DecidableRel H.Adj] [DecidableRel G.Adj] in
lemma nN {u:↥B}:u∈ fR H G S f B x↔
  ∀ y∈ S,H.Adj x y→ G.Adj u.val (f y):=by
 simp [fR]
omit [Fintype V] [DecidableRel H.Adj] in
lemma bU.u0 (h:bU d (Fintype.card W) G) (B:Finset W)
  (x:↥B) (U:Finset ↥B):
  ae (G.induce (B:Set W)) x U≤ b5 d (Fintype.card W):=by
 apply le_trans _ (h.b1 rfl x.val B)
 apply Finset.card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
 exact fun y hy=> Finset.mem_filter.mpr ⟨y.property,(Finset.mem_filter.mp hy).2⟩
lemma bU.k7 (h:bU d (Fintype.card W) G) (S:Finset V)
  (f:V→ W) (B:Finset W):
  eZ H S (fR H G S f B) d (Fintype.card W):=by
 intro x _
 let U:=H.neighborFinset x∩S
 let F (y:V):=B.filter fun w=>¬ G.Adj (f y) w
 have hu:(U.biUnion F).card≤ U.card*b5 d (Fintype.card W):=by
  apply Finset.card_biUnion_le.trans
  simpa only [Finset.sum_const,smul_eq_mul,ae,b5,F] using
   Finset.sum_le_sum (s:=U) fun y _=> h.b1 rfl (f y) B
 apply le_trans _ hu
 apply Finset.card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
 intro u hu
 have excluded {α:Type} [Fintype α] {D:Finset α} {u:α}
   (h:u∈ Finset.univ \ D):u∉D:=(Finset.mem_sdiff.mp h).2
 have ht:=excluded hu
 rw [nN] at ht
 push Not at ht
 obtain ⟨y,hy,e,hn⟩:=ht
 exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_inter.mpr
  ⟨(H.mem_neighborFinset _ _).mpr e,hy⟩,Finset.mem_filter.mpr ⟨u.property,fun e=> hn e.symm⟩⟩
end Kb
namespace Kb
open al
variable {V W:Type} [Fintype V] [Fintype W]
 {H:SimpleGraph V} [DecidableRel H.Adj] {G:SimpleGraph W} [DecidableRel G.Adj]
 {X S T:Finset V} {B:Finset W} {f:V→ W} {x y:V} {w:W}
 {d n M J Z r t a k:ℕ} {γ p ε δ η ρ:ℝ}
omit [Fintype W] [DecidableRel G.Adj] in
lemma a0.join (s:a0 H G S f) (hb:Disjoint (S.image f) B)
  (ht:T⊆Finset.univ \ S) {g:V→↥B} (hg:Set.InjOn g T)
  (ha:∀ x∈ a4 H S,g x∈ fR H G S f B x)
  (he:∀ x∈ T,∀ y∈ T,(H.Adj x y→(G.induce (B:Set W)).Adj (g x) (g y))):
  ∃ j,a0 H G (S∪T) j∧∀ x∈ S,j x=f x:=by
 let j (x:V):=if x∈ S then f x else (g x).val
 have hs (x) (hx:x∈ S):j x=f x:=if_pos hx
 have hn (x) (hx:x∈ T):j x=(g x).val:=if_neg (Finset.mem_sdiff.mp (ht hx)).2
 have hd (x) (hx:x∈ S) (y) (hy:y∈ T):j x≠j y:=by
  rw [hs x hx,hn y hy]
  exact fun eq=> Finset.disjoint_left.mp hb (Finset.mem_image.mpr ⟨x,hx,eq⟩) (g y).property
 have mV (x) (hx:x∈ T) (y) (hy:y∈ S) (e:H.Adj x y):G.Adj (j x) (j y):=by
  have hm:x∈ a4 H S:=kn.mpr ⟨(Finset.mem_sdiff.mp (ht hx)).2,y,hy,e⟩
  rw [hs y hy,hn x hx]
  exact (nN.mp (ha x hm)) y hy e
 refine ⟨j,⟨?_,?_⟩,hs⟩
 ·intro x hx y hy eq
  rcases Finset.mem_union.mp hx with hx|hx<;> rcases Finset.mem_union.mp hy with hy|hy
  ·rw [hs x hx,hs y hy] at eq
   exact s.inj hx hy eq
  ·exact (hd _ hx _ hy eq).elim
  ·exact (hd _ hy _ hx eq.symm).elim
  rw [hn x hx,hn y hy] at eq
  exact hg hx hy (Subtype.ext eq)
 intro x hx y hy e
 rcases Finset.mem_union.mp hx with hx|hx<;> rcases Finset.mem_union.mp hy with hy|hy
 ·rw [hs x hx,hs y hy]
  exact s.adj x hx y hy e
 ·exact (mV _ hy _ hx e.symm).symm
 ·exact mV _ hx _ hy e
 rw [hn x hx,hn y hy]
 exact he _ hx _ hy e
omit [DecidableRel G.Adj] [DecidableRel H.Adj] in
lemma a0.qE (s:a0 H G S f) (hw:Fintype.card W=Fintype.card V):
  (Finset.univ \ S.image f).card=Fintype.card V - S.card:=by
 rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
  Finset.card_image_of_injOn s.inj,hw]
omit [Fintype W] in
lemma vi (ha:0< a) (S T:Finset V) (hw:k≤ Fintype.card V)
  (h:(((Finset.univ \ S) \ T).card:ℝ)≤(1/(a:ℝ))*k):
  a*(Fintype.card V - (S∪T).card)≤ Fintype.card V:=by
 have he:(Finset.univ \ S) \ T=Finset.univ \ (S∪T):=by
  ext
  simp only [Finset.mem_sdiff,Finset.mem_union]
  tauto
 rw [he,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
  div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),mul_comm] at h
 exact le_trans (by exact_mod_cast h:a*(Fintype.card V - (S∪T).card)≤ k) hw
end Kb
namespace Ks.al
variable {V W I:Type} {X Y F:Finset V} {B S T A:Finset W}
 {x y z:V} {v:W} {C D:V→ Finset W} {d c:ℕ} {ζ ε p u τ ρ a:ℝ}
def bJ (B S T:Finset W):=
 max 0 ((B.card:ℝ)*(S∩T).card - S.card*(T.card:ℝ))
def b6 (B:Finset W) (F:Finset V) (C:V→ Finset W):=
 ∑ x∈ F,∑ y∈ F,bJ B (C x) (C y)
def dh (B S:Finset W) (v:W):=
 (S.card:ℝ) - B.card*(if v∈ S then (1:ℝ) else 0)
lemma lw (B S T:Finset W):bJ B S T=bJ B T S:=by
 unfold bJ
 rw [Finset.inter_comm,mul_comm (S.card:ℝ)]
lemma fe (B S T:Finset W):0≤ bJ B S T:=le_max_left _ _
lemma qf (B:Finset W) (hs:S⊆B) (T:Finset W):
  bJ B S T≤(B.card:ℝ)^2:=by
 apply max_le (sq_nonneg _)
 rw [sq]
 apply (sub_le_self _ (by positivity)).trans
 exact mul_le_mul_of_nonneg_left
  (Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_left.trans hs))) (by positivity)
lemma i9 (B S A:Finset W):
  ∑ v∈ A,dh B S v=(A.card:ℝ)*S.card - B.card*((S∩A).card:ℝ):=by
 unfold dh
 rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,
  Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.inter_comm]
lemma pQ (hs:S⊆B) (ht:T⊆B):
  ∑ v∈ B,dh B S v*dh B T v≤ B.card*bJ B S T:=by
 have h (v:W):
   dh B S v*dh B T v=
    (S.card:ℝ)*dh B T v -
    (B.card:ℝ)*(if v∈ S then dh B T v else 0):=by
  unfold dh
  by_cases hv:v∈ S<;> simp only [hv,↓reduceIte]<;> ring
 simp_rw [h]
 rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hs,i9,i9,
  Finset.inter_eq_left.mpr ht,Finset.inter_comm T S]
 apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg (α:=ℝ) B.card))
 ring_nf
 exact le_rfl
lemma wz (h:X⊆F):
  b6 B X C≤ b6 B F C:=by
 apply (Finset.sum_le_sum (s:=X) fun x _=>
  Finset.sum_le_sum_of_subset_of_nonneg (f:=fun y=> bJ B (C x) (C y))
   h (fun _ _ _=> fe _ _ _)).trans
 exact Finset.sum_le_sum_of_subset_of_nonneg h
  (fun _ _ _=> Finset.sum_nonneg fun _ _=> fe _ _ _)
lemma pS (hc:∀ x∈ X,C x⊆B):
  ∑ v∈ B,(∑x∈ X,dh B (C x) v)^2≤ B.card*b6 B X C:=by
 simp_rw [sq,Finset.sum_mul_sum]
 rw [Finset.sum_comm,b6,Finset.mul_sum]
 refine Finset.sum_le_sum fun x hx=>?_
 rw [Finset.sum_comm,Finset.mul_sum]
 exact Finset.sum_le_sum fun y hy=> pQ (hc x hx) (hc y hy)
lemma pd (hc:∀ x∈ X,C x⊆B) (hx:X⊆F) (ha:A⊆B):
  (∑x∈ X,((A.card:ℝ)*(C x).card - B.card*((C x∩A).card:ℝ)))^2≤
   A.card*(B.card*b6 B F C):=by
 simp_rw [← i9]
 rw [Finset.sum_comm]
 apply sq_sum_le_card_mul_sum_sq.trans
 apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
 exact (Finset.sum_le_sum_of_subset_of_nonneg ha (fun _ _ _=> sq_nonneg _)).trans
  ((pS hc).trans (mul_le_mul_of_nonneg_left (wz hx) (Nat.cast_nonneg _)))
end Ks.al
namespace Ks.al
variable {V W I:Type} {X Y F:Finset V} {B S T A:Finset W}
 {x y z:V} {v:W} {C D:V→ Finset W} {d c:ℕ} {ζ ε p u τ ρ a:ℝ}
lemma wA (B:Finset W) (F:Finset V) (C:V→ Finset W):
  0≤ b6 B F C:=
 Finset.sum_nonneg fun _ _=> Finset.sum_nonneg fun _ _=> fe _ _ _
lemma pR (hc:0< c) (hu:0< u)
  (hs:8*τ≤ρ*u) (hb:(B.card:ℝ)≤2*c)
  (ha:ρ*c/2≤(A.card:ℝ)) (hl:u*c≤(S.card:ℝ))
  (hf:((S∩A).card:ℝ)≤τ*c):
  2*τ*(c:ℝ)^2≤(A.card:ℝ)*S.card - B.card*((S∩A).card:ℝ):=by
 linarith only [mul_le_mul ha hl (by positivity) (Nat.cast_nonneg _),
  mul_le_mul hb hf (Nat.cast_nonneg _) (by positivity),
  mul_le_mul_of_nonneg_right hs (sq_nonneg (c:ℝ))]
lemma oV (hc:0< c) (hρ:0<ρ) (hu:0< u) (hτ:0<τ)
  (hs:8*τ≤ρ*u) (hb:(B.card:ℝ)≤2*c)
  (ha:A⊆B) (ha':ρ*c/2≤(A.card:ℝ)) (hx:X⊆F)
  (hn:ρ*c≤(X.card:ℝ)) (hl:∀ x∈ X,C x⊆B∧u*c≤((C x).card:ℝ))
  (he:b6 B F C<(ρ*τ)^2*(c:ℝ)^4):
  ∃ x∈ X,τ*c≤((C x∩A).card:ℝ):=by
 by_contra! h
 have hd:=pd (C:=C) (fun x hx=>(hl x hx).1) hx ha
 have hh:=Finset.sum_le_sum (s:=X) fun x hx=> pR hc hu hs hb ha'
  (hl x hx).2 (h x hx).le
 rw [Finset.sum_const,nsmul_eq_mul] at hh
 have j7:=(mul_le_mul_of_nonneg_right hn (show 0≤2*τ*(c:ℝ)^2 by positivity)).trans hh
 have h₁:=(pow_le_pow_left₀ (show 0≤ρ*c*(2*τ*(c:ℝ)^2) by positivity) j7 2).trans hd
 have h₂:(A.card:ℝ)≤2*c:=(Nat.cast_le.mpr (Finset.card_le_card ha)).trans hb
 have h₃:=mul_le_mul_of_nonneg_right (mul_le_mul h₂ hb (Nat.cast_nonneg _) (by positivity))
  (wA B F C)
 have h₄:=mul_lt_mul_of_pos_left he (show 0<(2:ℝ)*c*(2*c) by positivity)
 linarith only [h₁,h₃,h₄]
end Ks.al
namespace Ks.al
variable {V W I:Type} {X Y F:Finset V} {B S T A:Finset W}
 {x y z:V} {v:W} {C D:V→ Finset W} {d c:ℕ} {ζ ε p u τ ρ a:ℝ}
def fC (B:Finset W) (C D:V→ Finset W) (y z:V):=
 max 0 (bJ B (D y) (D z) - bJ B (C y) (C z))
lemma wR (hc:D y⊆B):fC B C D y z≤(B.card:ℝ)^2:=
 max_le (sq_nonneg _) ((sub_le_self _ (fe _ _ _)).trans (qf B hc _))
lemma wy (h:∀ y∈ F,y∉X→ D y=C y)
  (hs:∀ y∈ F∩X,∑ z∈ F,fC B C D y z≤ a):
  b6 B F D≤ b6 B F C+2*((F∩X).card:ℝ)*a:=by
 let t (y z):=if y∈ X then fC B C D y z else 0
 have hn (y z):0≤ t y z:=by
  unfold t
  split
  ·exact le_max_left _ _
  exact le_rfl
 have hx (y z:V) (hy:y∈ X):
   bJ B (D y) (D z)≤ bJ B (C y) (C z)+t y z:=by
  unfold t
  rw [if_pos hy,add_comm,← sub_le_iff_le_add]
  exact le_max_right _ _
 have hh (y) (hy:y∈ F) (z) (hz:z∈ F):
   bJ B (D y) (D z)≤ bJ B (C y) (C z)+t y z+t z y:=by
  by_cases u:y∈ X
  ·exact (hx y z u).trans (le_add_of_nonneg_right (hn _ _))
  by_cases v:z∈ X
  ·rw [lw B (D y),lw B (C y)]
   exact (hx z y v).trans (add_le_add_left (le_add_of_nonneg_right (hn _ _)) _)
  rw [h y hy u,h z hz v]
  exact (le_add_of_nonneg_right (hn y z)).trans (le_add_of_nonneg_right (hn z y))
 have ht:∑ y∈ F,∑ z∈ F,t y z≤((F∩X).card:ℝ)*a:=by
  simp only [t,← Finset.ite_sum_zero,← Finset.sum_filter,Finset.filter_mem_eq_inter]
  exact (Finset.sum_le_sum hs).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])
 have hu:=Finset.sum_le_sum (s:=F) fun y hy=> Finset.sum_le_sum (hh y hy)
 simp only [Finset.sum_add_distrib] at hu
 rw [Finset.sum_comm (f:=fun y z=> t z y)] at hu
 unfold b6
 linarith only [hu,ht]
end Ks.al
namespace Ks.al
variable {V W I:Type} {X Y F:Finset V} {B S T A:Finset W}
 {x y z:V} {v:W} {C D:V→ Finset W} {d c:ℕ} {ζ ε p u τ ρ a:ℝ}
variable {G:SimpleGraph W} [DecidableRel G.Adj] {b:ℝ}
def cM (G:SimpleGraph W) [DecidableRel G.Adj] (v:W) (S:Finset W):=
 S.filter (G.Adj v)
def fee (G:SimpleGraph W) [DecidableRel G.Adj] (a:ℝ) (c:ℕ) (F:Finset V)
  (C:V→ Finset W) (y:V) (v:W):=
 c*|bI G a (C y) v|+
  ∑ z∈ F,|bI G a (C y∩C z) v|
lemma vT (G:SimpleGraph W) [DecidableRel G.Adj] (v:W) (S T:Finset W):
  cM G v S∩T=cM G v (S∩T):=by
 ext
 simp only [cM,Finset.mem_inter,Finset.mem_filter]
 tauto
lemma lC (G:SimpleGraph W) [DecidableRel G.Adj] (a:ℝ) (c:ℕ)
  (F:Finset V) (C:V→ Finset W) (y:V) (v:W):
  0≤ fee G a c F C y v:=
 add_nonneg (by positivity) (Finset.sum_nonneg fun _ _=> abs_nonneg _)
lemma vV (ht:T⊆B) (hb:(B.card:ℝ)≤2*c)
  (ha:a∈ Set.Icc (0:ℝ) 1) (G:SimpleGraph W) [DecidableRel G.Adj] (v:W):
  bJ B (cM G v S) T - bJ B S T≤
   2*c*(|bI G a S v|+|bI G a (S∩T) v|):=by
 have ht':=(Nat.cast_le (α:=ℝ) |>.mpr (Finset.card_le_card ht)).trans hb
 have hh:a*((B.card:ℝ)*(S∩T).card - S.card*(T.card:ℝ))≤ bJ B S T:=
  (mul_le_mul_of_nonneg_left (le_max_right 0 _) ha.1).trans
   (mul_le_of_le_one_left (fe _ _ _) ha.2)
 have h₁:=mul_le_mul (neg_le_abs (bI G a S v)) ht'
  (Nat.cast_nonneg _) (abs_nonneg _)
 have h₂:=mul_le_mul (le_abs_self (bI G a (S∩T) v)) hb
  (Nat.cast_nonneg _) (abs_nonneg _)
 rw [sub_le_iff_le_add]
 apply max_le (add_nonneg (by positivity) (fe _ _ _))
 rw [vT]
 change (B.card:ℝ)*aq G v (S∩T) - aq G v S*(T.card:ℝ)≤_
 unfold bI at h₁ h₂ ⊢
 linarith only [h₁,h₂,hh]
lemma vU (hc:0< c) (h:fee G a c F C y v≤ζ*(c:ℝ)^2):
  a*(C y).card - ζ*c≤((cM G v (C y)).card:ℝ):=by
 have hh:|bI G a (C y) v|≤ζ*c:=by
  apply le_of_mul_le_mul_left _ (show 0<(c:ℝ) by positivity)
  exact le_trans (le_add_of_nonneg_right (Finset.sum_nonneg (s:=F)
   (fun z _=> abs_nonneg (bI G a (C y∩C z) v)))) (h.trans_eq (by ring))
 have he:=(abs_le.mp hh).1
 unfold bI at he
 change _≤(aq G v (C y):ℝ)
 linarith only [he]
end Ks.al
namespace Ks.al
variable {V W I:Type} {X Y F:Finset V} {B S T A:Finset W}
 {x y z:V} {v:W} {C D:V→ Finset W} {d c:ℕ} {ζ ε p u τ ρ a:ℝ}
variable {G:SimpleGraph W} [DecidableRel G.Adj] {b:ℝ}
lemma wQ (hc:∀ z∈ F,C z⊆B) (hf:(F.card:ℝ)≤2*c)
  (hb:(B.card:ℝ)≤2*c) (hx:((F∩X).card:ℝ)≤ζ*c)
  (ha:a∈ Set.Icc (0:ℝ) 1) (hy:y∈ F)
  (hm:D y=cM G v (C y)) (hs:∀ z∈ F,z∉X→ D z=C z)
  (he:fee G a c F C y v≤ζ*(c:ℝ)^2):
  ∑ z∈ F,fC B C D y z≤10*ζ*(c:ℝ)^3:=by
 let e:=fun z=>|bI G a (C y∩C z) v|
 let b:=|bI G a (C y) v|
 have h₀:D y⊆B:=hm ▸ (show cM G v (C y)⊆B from
  (Finset.filter_subset _ _).trans (hc y hy))
 have h (z) (hz:z∈ F):fC B C D y z≤
   2*c*(b+e z)+(if z∈ X then (2*(c:ℝ))^2 else 0):=by
  have bD:0≤2*c*(b+e z):=by unfold b e;positivity
  by_cases hzx:z∈ X
  ·rw [if_pos hzx]
   exact (wR h₀).trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2).trans
    (le_add_of_nonneg_left bD))
  rw [if_neg hzx,add_zero,fC,hm,hs z hz hzx]
  exact max_le bD (vV (hc z hz) hb ha G v)
 apply (Finset.sum_le_sum h).trans
 rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
  nsmul_eq_mul,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.sum_const,nsmul_eq_mul]
 change (c:ℝ)*b+(∑z∈ F,e z)≤ζ*(c:ℝ)^2 at he
 have hn:0≤∑ z∈ F,e z:=Finset.sum_nonneg (fun _ _=> abs_nonneg _)
 have hh:=mul_le_mul_of_nonneg_right hf (show 0≤(c:ℝ)*b by unfold b;positivity)
 have hp:=mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) c)
 have hu:=mul_le_mul_of_nonneg_left hx (sq_nonneg (c:ℝ))
 linarith only [hh,hp,hu,mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α:=ℝ) c),
  mul_nonneg (sq_nonneg (c:ℝ)) (show 0≤ζ*c from (Nat.cast_nonneg _).trans hx)]
lemma x2 (hc:∀ z∈ F,C z⊆B) (hf:(F.card:ℝ)≤2*c)
  (hb:(B.card:ℝ)≤2*c) (hx:((F∩X).card:ℝ)≤ζ*c)
  (ha:a∈ Set.Icc (0:ℝ) 1)
  (hm:∀ y∈ F∩X,D y=cM G v (C y))
  (hs:∀ z∈ F,z∉X→ D z=C z)
  (he:∀ y∈ F∩X,fee G a c F C y v≤ζ*(c:ℝ)^2):
  b6 B F D≤ b6 B F C+(F∩X).card*(20*ζ*(c:ℝ)^3):=by
 exact (wy hs (fun y hy=>
   wQ hc hf hb hx ha (Finset.mem_inter.mp hy).1 (hm y hy) hs (he y hy))).trans_eq
  (by ring)
end Ks.al
namespace Ks.al
variable {V W I:Type} {X Y F:Finset V} {B S T A:Finset W}
 {x y z:V} {v:W} {C D:V→ Finset W} {d c:ℕ} {ζ ε p u τ ρ a:ℝ}
variable {G:SimpleGraph W} [DecidableRel G.Adj] {b:ℝ}
lemma xZ (h:G.IsUniform ε A B) (hc:C y⊆B)
  (ha:(A.card:ℝ)≤2*c) (hb:(B.card:ℝ)≤2*c) (hf:(F.card:ℝ)≤2*c):
  ∑ v∈ A,fee G (a5 G A B) c F C y v≤24*ε*(c:ℝ)^3:=by
 have hε:=h.pos
 have hs (T:Finset W) (ht:T⊆B):
   ∑ v∈ A,|bI G (a5 G A B) T v|≤8*ε*(c:ℝ)^2:=by
  apply (x1 h ht).trans
  apply le_trans (b:=2*ε*(2*c)*(2*c))
  ·gcongr
  exact le_of_eq (by ring)
 unfold fee
 rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_comm]
 have hu:=Finset.sum_le_sum (s:=F) fun z _=> hs (C y∩C z) (Finset.inter_subset_left.trans hc)
 rw [Finset.sum_const,nsmul_eq_mul] at hu
 have he:=hu.trans (mul_le_mul_of_nonneg_right hf (by positivity))
 linarith only [he,mul_le_mul_of_nonneg_left (hs _ hc) (Nat.cast_nonneg (α:=ℝ) c)]
lemma w1 (A:Finset W) (U:V→ Finset W) (F:V→ Finset V)
  (X:Finset V) (hx:X.card≤ d) (C:V→ Finset W)
  (hu:∀ y∈ X,G.IsUniform ε A (U y))
  (ai:∀ y∈ X,C y⊆U y)
  (ha:(A.card:ℝ)≤2*c) (hb:∀ y∈ X,((U y).card:ℝ)≤2*c)
  (hf:∀ y∈ X,((F y).card:ℝ)≤2*c)
  (hs:S⊆A) (hs':τ*c≤(S.card:ℝ)) (hc:0< c)
  (hτ:0<τ) (hε:0<ε) (hζ:0<ζ) (he:24*d*ε≤τ*ζ):
  ∃ v∈ S,∀ y∈ X,fee G (a5 G A (U y)) c (F y) C y v≤ζ*(c:ℝ)^2:=by
 let cost (y:V):=fee G (a5 G A (U y)) c (F y) C y
 have hn:S.Nonempty:=Finset.card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp
  (show 0<(S.card:ℝ) from (by positivity:0<τ*c).trans_le hs'))
 have h:∑ v∈ S,∑ y∈ X,cost y v≤∑ _v∈ S,ζ*(c:ℝ)^2:=by
  apply (Finset.sum_le_sum_of_subset_of_nonneg hs
   (fun _ _ _=> Finset.sum_nonneg fun _ _=> lC _ _ _ _ _ _ _)).trans
  rw [Finset.sum_comm]
  apply (Finset.sum_le_sum (s:=X) fun y hy=> xZ (hu y hy) (ai y hy)
   ha (hb y hy) (hf y hy)).trans
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx) (by positivity))
  linarith only [mul_le_mul_of_nonneg_right he (show 0≤(c:ℝ)^3 by positivity),
   mul_le_mul_of_nonneg_right hs' (show 0≤ζ*(c:ℝ)^2 by positivity)]
 obtain ⟨v,hv,hv'⟩:=Finset.exists_le_of_sum_le hn h
 exact ⟨v,hv,fun y hy=>(Finset.single_le_sum (f:=fun x=> cost x v)
  (fun _ _=> lC _ _ _ _ _ _ _) hy).trans hv'⟩
end Ks.al
namespace Ks.al
variable {V W I:Type} {X Y F:Finset V} {B S T A:Finset W}
 {x y z:V} {v:W} {C D:V→ Finset W} {d c:ℕ} {ζ ε p u τ ρ a:ℝ}
variable {G:SimpleGraph W} [DecidableRel G.Adj] {b:ℝ}
variable {H:SimpleGraph V} [DecidableRel H.Adj] {U R:Finset V}
def dK (H:SimpleGraph V) [DecidableRel H.Adj] (F R:Finset V):=
 ∑ y∈ F,(aq H y R:ℝ)
def c9 (H:SimpleGraph V) [DecidableRel H.Adj] (X:Finset V) (x:V):=
 X.filter (H.Adj x)
lemma d5:y∈ c9 H X x↔y∈ X∧H.Adj x y:=Finset.mem_filter
lemma fG [Fintype V] (hd:H.maxDegree≤ d) (X:Finset V) (x:V):
  (c9 H X x).card≤ d:=by
 have hs:c9 H X x⊆H.neighborFinset x:=
  fun _ h=>(H.mem_neighborFinset _ _).mpr (d5.mp h).2
 exact (Finset.card_le_card hs).trans ((H.degree_le_maxDegree _).trans hd)
lemma m2 (hx:x∉R) (y:V):
  aq H y (insert x R)=aq H y R+if H.Adj x y then 1 else 0:=by
 unfold aq
 rw [Finset.filter_insert]
 by_cases h:H.Adj x y
 ·rw [if_pos h.symm,if_pos h,Finset.card_insert_of_notMem
   (fun e=> hx (Finset.mem_filter.mp e).1)]
 rw [if_neg (fun e=> h e.symm),if_neg h,add_zero]
lemma x6 (hF:F⊆X) (hx:x∉R):
  dK H F (insert x R)=dK H F R+(F∩c9 H X x).card:=by
 have he:F.filter (H.Adj x)=F∩c9 H X x:=by
  ext y
  simp only [Finset.mem_inter,d5,Finset.mem_filter]
  exact ⟨fun h=>⟨h.1,hF h.1,h.2⟩,fun h=>⟨h.1,h.2.2⟩⟩
 simp only [dK,m2 hx,Nat.cast_add,Finset.sum_add_distrib]
 congr 1
 rw [← Nat.cast_sum,← Finset.card_filter,he]
lemma x7 [Fintype V] (hd:H.maxDegree≤ d) (R F:Finset V):
  dK H F R≤(F.card:ℝ)*d:=by
 unfold dK
 exact (Finset.sum_le_sum (s:=F) fun y _=>
  Nat.cast_le (α:=ℝ) |>.mpr (show aq H y R≤ d from fG hd R y)).trans_eq
  (by rw [Finset.sum_const,nsmul_eq_mul])
end Ks.al
namespace Ks.al
variable {V W I:Type} {X Y F:Finset V} {B S T A:Finset W}
 {x y z:V} {v:W} {C D:V→ Finset W} {d c:ℕ} {ζ ε p u τ ρ a:ℝ}
variable {G:SimpleGraph W} [DecidableRel G.Adj] {b:ℝ}
variable {H:SimpleGraph V} [DecidableRel H.Adj] {U R:Finset V}
def cw (H:SimpleGraph V) [DecidableRel H.Adj] (R F:Finset V)
  (B:Finset W) (C:V→ Finset W) (c:ℕ) (ζ:ℝ):=
 b6 B F C≤ dK H F R*(20*ζ*(c:ℝ)^3)
lemma cw.start (h:∀ y∈ F,C y=B):cw H ∅ F B C c ζ:=by
 have hh:b6 B F C=0:=by
  apply Finset.sum_eq_zero
  intro y hy
  apply Finset.sum_eq_zero
  intro z hz
  simp [bJ,h y hy,h z hz]
 simp [cw,hh,dK,aq]
lemma cw.step [Fintype V] (h:cw H R F B C c ζ) (hx:x∉R)
  (hF:F⊆X) (hd:H.maxDegree≤ d) (hh:(d:ℝ)≤ζ*c)
  (hc:∀ z∈ F,C z⊆B) (hf:(F.card:ℝ)≤2*c)
  (hb:(B.card:ℝ)≤2*c) (ha:a∈ Set.Icc (0:ℝ) 1)
  (hm:∀ y∈ c9 H X x,D y=cM G v (C y))
  (hs:∀ z∈ X,z∉c9 H X x→ D z=C z)
  (he:∀ y∈ F∩c9 H X x,fee G a c F C y v≤ζ*(c:ℝ)^2):
  cw H (insert x R) F B D c ζ:=by
 have hl:((F∩c9 H X x).card:ℝ)≤ζ*c:=
  (Nat.cast_le.mpr ((Finset.card_le_card Finset.inter_subset_right).trans
   (fG hd X x))).trans hh
 unfold cw
 rw [x6 hF hx,add_mul]
 apply le_trans _ (add_le_add h (le_refl _))
 exact x2 hc hf hb hl ha (fun y hy=> hm y (Finset.mem_inter.mp hy).2)
  (fun y hy=> hs y (hF hy)) he
lemma cw.bound [Fintype V] (h:cw H R F B C c ζ) (hd:H.maxDegree≤ d)
  (hf:(F.card:ℝ)≤2*c) (hc:0< c) (hz:0<ζ)
  (he:40*d*ζ<(ρ*τ)^2):b6 B F C<(ρ*τ)^2*(c:ℝ)^4:=by
 apply lt_of_le_of_lt h
 apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right ((x7 hd R F).trans
  (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _))) (show 0≤20*ζ*(c:ℝ)^3 by positivity))
 linarith only [mul_lt_mul_of_pos_right he (show 0<(c:ℝ)^4 by positivity)]
end Ks.al
namespace Ks.al
variable {V W I:Type} {X Y F:Finset V} {B S T A:Finset W}
 {x y z:V} {v:W} {C D:V→ Finset W} {d c:ℕ} {ζ ε p u τ ρ a:ℝ}
variable {G:SimpleGraph W} [DecidableRel G.Adj] {b:ℝ}
variable {H:SimpleGraph V} [DecidableRel H.Adj] {U R:Finset V}
variable {γ η:ℝ} {t:ℕ}
def a9 (p:ℝ) (t:ℕ):=(p/2)^(t+1)
lemma iS (hp:0< p) (t:ℕ):0< a9 p t:=
 pow_pos (by positivity) _
lemma ou (hp:0< p) (hp':p≤1) (t:ℕ):a9 p t≤1:=
 pow_le_one₀ (by positivity) (by linarith)
lemma kS (hp:0< p) (hp':p≤1) (ht:t≤ d):
  a9 p d≤ a9 p t:=
 pow_le_pow_of_le_one (by positivity) (by linarith) (Nat.succ_le_succ ht)
structure e0 (d c:ℕ) (p γ ρ τ ζ ε:ℝ):Prop where
 size:0< c
 cc:0< p
 upper:p≤1
 fraction:0<ρ
 small:ρ≤1
 free:0<τ
 ak:8*τ≤ρ*a9 p d
 initial:γ≤ a9 p d/2
 bw:0<ζ
 change:2*ζ≤ p*a9 p d
 dK:(d:ℝ)≤ζ*c
 variance:40*d*ζ<(ρ*τ)^2
 regular:0<ε
 pick:24*d*ε≤τ*ζ
lemma p8 (d:ℕ) (hp:0< p) (hp':p≤1)
  (hγ:γ≤ a9 p d/2) (hρ:0<ρ) (hρ':ρ≤1):
  ∃ τ ζ ε C,∀ c≥ C,e0 d c p γ ρ τ ζ ε:=by
 let u:=a9 p d
 have hu:0< u:=iS hp _
 let τ:=ρ*u/8
 have hτ:0<τ:=by unfold τ;positivity
 let ζ:=min (p*u/2) ((ρ*τ)^2/(40*d+1))
 have hζ:0<ζ:=by unfold ζ;positivity
 let ε:=τ*ζ/(24*d+1)
 obtain ⟨C,hC⟩:=exists_nat_ge ((d:ℝ)/ζ)
 refine ⟨τ,ζ,ε,C+1,fun c hc=>⟨by omega,hp,hp',hρ,hρ',hτ,?_,hγ,hζ,?_,?_,?_,
  by unfold ε;positivity,?_⟩⟩
 ·exact le_of_eq (by unfold τ u;ring)
 ·change 2*ζ≤ p*u
  linarith only [show ζ≤ p*u/2 from min_le_left _ _]
 ·rw [mul_comm ζ,← div_le_iff₀ hζ]
  exact hC.trans (Nat.cast_le.mpr (by omega))
 ·have hh:=(le_div_iff₀ (show 0<(40:ℝ)*d+1 by positivity)).mp
   (show ζ≤(ρ*τ)^2/(40*d+1) from min_le_right _ _)
  linarith only [hζ,hh]
 unfold ε
 rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
 linarith only [mul_pos hτ hζ]
lemma e0.next (b:e0 d c p γ ρ τ ζ ε)
  (ht:t≤ d) (ha:p≤ a) (hh:a9 p t*c≤((C y).card:ℝ))
  (he:fee G a c F C y v≤ζ*(c:ℝ)^2):
  a9 p (t+1)*c≤((cM G v (C y)).card:ℝ):=by
 apply le_trans _ (vU b.size he)
 have h₁:=mul_le_mul_of_nonneg_left (kS b.cc b.upper ht) b.cc.le
 have h₂:=mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) (C y).card)
 have h₃:=mul_le_mul_of_nonneg_left hh b.cc.le
 have hw:a9 p (t+1)=a9 p t*(p/2):=pow_succ _ _
 rw [hw]
 linarith only [h₂,h₃,mul_le_mul_of_nonneg_right (b.change.trans h₁) (Nat.cast_nonneg (α:=ℝ) c)]
lemma e0.gM [Fintype V] (b:e0 d c p γ ρ τ ζ ε)
  (hd:H.maxDegree≤ d) (h:cw H R F B C c ζ)
  (hf:(F.card:ℝ)≤2*c) (hb:(B.card:ℝ)≤2*c)
  (ha:A⊆B) (ha':ρ*c/2≤(A.card:ℝ))
  (hx:X⊆F) (hn:ρ*c≤(X.card:ℝ))
  (hl:∀ x∈ X,C x⊆B∧a9 p (aq H x R)*c≤((C x).card:ℝ)):
  ∃ x∈ X,τ*c≤((C x∩A).card:ℝ):=by
 refine oV b.size b.fraction (iS b.cc _) b.free b.ak hb
  ha ha' hx hn (fun x hx=>⟨(hl x hx).1,?_⟩)
  (h.bound hd hf b.size b.bw b.variance)
 exact le_trans (mul_le_mul_of_nonneg_right
  (kS b.cc b.upper (fG hd R x:aq H x R≤ d))
  (Nat.cast_nonneg _)) (hl x hx).2
end Ks.al
namespace Ks.al
variable {V W I:Type} [Fintype V] [Fintype W] [Fintype I]
 {H:SimpleGraph V} [DecidableRel H.Adj] {G:SimpleGraph W} [DecidableRel G.Adj]
 {x y z:V} {w v:W} {i:I} {R:Finset V} {C D:V→ Finset W} {g:V→ W}
structure b7 (H:SimpleGraph V) [DecidableRel H.Adj]
  (G:SimpleGraph W) [DecidableRel G.Adj] (I:Type) [Fintype I] where
 U:I→ Finset W
 X:Finset V
 A:Finset V
 L:V→ Finset W
 f:V→ I
 d:ℕ
 c:ℕ
 p:ℝ
 γ:ℝ
 ρ:ℝ
 τ:ℝ
 ζ:ℝ
 ε:ℝ
 η:ℝ
 β:ℝ
 degree:H.maxDegree≤ d
 parts:bP G U c ε η
 assignment:iT H G U X A L f c ε p γ β
 rates:e0 d c p γ ρ τ ζ ε
 bS:β≤ρ/2
def b7.d6 (b:b7 H G I) (i:I):=
 bl b.f (b.X \ b.A) i
structure bV (b:b7 H G I) (R:Finset V)
  (C:V→ Finset W) (g:V→ W):Prop where
 sub:R⊆b.X
 inj:Set.InjOn g R
 part:∀ y∈ R,g y∈ b.U (b.f y)
 lists:∀ y∈ R,y∈ b.A→ g y∈ b.L y
 adj:∀ x∈ R,∀ y∈ R,H.Adj x y→ G.Adj (g x) (g y)
 region:∀ y∈ b.X,C y⊆b.U (b.f y)
 b8:∀ y∈ b.A,C y⊆b.L y
 links:∀ y∈ b.X,∀ w∈ C y,∀ z∈ R,H.Adj y z→ G.Adj w (g z)
 a9:∀ y∈ b.X,al.a9 b.p (aq H y R)*b.c≤((C y).card:ℝ)
 e9:∀ i,cw H R (b.d6 i) (b.U i) C b.c b.ζ
variable (b:b7 H G I)
lemma b7.iE (i:I):((b.U i).card:ℝ)≤2*b.c:=by
 exact_mod_cast (show (b.U i).card≤2*b.c from (b.parts.size i).2.trans
  (by have:=b.rates.size;omega))
lemma b7.kG (i:I):((b.d6 i).card:ℝ)≤2*b.c:=by
 apply le_trans (Nat.cast_le.mpr (Finset.card_le_card
  (iO (f:=b.f) (i:=i) (show b.X \ b.A⊆b.X from Finset.sdiff_subset))))
 apply (b.assignment.aj i).trans
 exact mul_le_mul_of_nonneg_right (by linarith only [b.bS,b.rates.small]) (Nat.cast_nonneg _)
lemma b7.gr (h:y∈ b.d6 i):y∈ b.X∧b.f y=i:=
 ⟨(Finset.mem_sdiff.mp (d4.mp h).1).1,(d4.mp h).2⟩
lemma b7.start [Nonempty W]:
  ∃ C g,bV b ∅ C g:=by
 let C (y:V):=if y∈ b.A then b.U (b.f y)∩b.L y else b.U (b.f y)
 refine ⟨C,fun _=> Classical.arbitrary W,Finset.empty_subset _,by simp,
  by simp,by simp,by simp,?_,?_,by simp,?_,?_⟩
 ·intro y _
  unfold C
  split
  ·exact Finset.inter_subset_left
  exact Finset.Subset.refl _
 ·intro y hy
  simp only [C,if_pos hy]
  exact Finset.inter_subset_right
 ·intro y _
  simp only [aq,Finset.filter_empty,Finset.card_empty]
  by_cases hy:y∈ b.A
  ·simp only [C,if_pos hy]
   apply le_trans _ (b.assignment.aP y hy)
   exact mul_le_mul_of_nonneg_right
    (by simp only [a9,zero_add,pow_one]; linarith only [b.rates.cc]) (Nat.cast_nonneg _)
  simp only [C,if_neg hy]
  exact le_trans (mul_le_of_le_one_left (Nat.cast_nonneg _)
   (ou b.rates.cc b.rates.upper _)) (Nat.cast_le.mpr (b.parts.size _).1)
 intro i
 apply cw.start
 intro y h
 have he:=d4.mp h
 simp only [C,if_neg (Finset.mem_sdiff.mp he.1).2,he.2]
end Ks.al
namespace Ks.al
variable {V W I:Type} [Fintype V] [Fintype W] [Fintype I]
 {H:SimpleGraph V} [DecidableRel H.Adj] {G:SimpleGraph W} [DecidableRel G.Adj]
 {x y z:V} {w v:W} {i:I} {R:Finset V} {C D:V→ Finset W} {g:V→ W}
variable {b:b7 H G I}
lemma bV.choose (s:bV b R C g) (hx:x∈ b.X)
  (hs:b.τ*b.c≤((C x \ R.image g).card:ℝ)):
  ∃ v∈ C x \ R.image g,∀ y∈ c9 H b.X x,
   fee G (a5 G (b.U (b.f x)) (b.U (b.f y))) b.c (b.d6 (b.f y)) C y v≤
    b.ζ*(b.c:ℝ)^2:=by
 exact w1 (b.U (b.f x)) (fun y=> b.U (b.f y)) (fun y=> b.d6 (b.f y))
  (c9 H b.X x) (fG b.degree _ _) C
  (fun y hy=>(b.assignment.adjacent x hx y (d5.mp hy).1 (d5.mp hy).2).2.1)
  (fun y hy=> s.region y (d5.mp hy).1) (b.iE _)
  (fun _ _=> b.iE _) (fun _ _=> b.kG _)
  (Finset.sdiff_subset.trans (s.region x hx)) hs b.rates.size b.rates.free
  b.rates.regular b.rates.bw b.rates.pick
lemma bV.extend (s:bV b R C g) (hx:x∈ b.X) (hr:x∉R)
  (hs:b.τ*b.c≤((C x \ R.image g).card:ℝ)):
  ∃ D g',bV b (insert x R) D g':=by
 obtain ⟨v,hv,he⟩:=s.choose hx hs
 obtain ⟨hc,hv⟩:=Finset.mem_sdiff.mp hv
 let g':=Function.update g x v
 have aW:g' x=v:=Function.update_self _ _ _
 have dk (y) (hy:y∈ R):g' y=g y:=
  Function.update_of_ne (fun h:y=x=> hr (h ▸ hy)) _ _
 have hf (y) (hy:y∈ R):g' y≠g' x:=by
  rw [dk _ hy,aW]
  exact fun h=> hv (Finset.mem_image.mpr ⟨y,hy,h⟩)
 let D (y:V):=if H.Adj x y then cM G v (C y) else C y
 have ai (y):D y⊆C y:=by
  unfold D
  split
  ·exact Finset.filter_subset _ _
  exact Finset.Subset.refl _
 refine ⟨D,g',Finset.insert_subset hx s.sub,?_,?_,?_,?_,
  fun y hy=>(ai y).trans (s.region y hy),fun y hy=>(ai y).trans (s.b8 y hy),?_,?_,?_⟩
 ·intro a ha z hz eq
  rcases Finset.mem_insert.mp ha with rfl|ha'<;> rcases Finset.mem_insert.mp hz with rfl|hz'
  ·rfl
  ·exact ((hf z hz') eq.symm).elim
  ·exact ((hf a ha') eq).elim
  rw [dk _ ha',dk _ hz'] at eq
  exact s.inj ha' hz' eq
 ·intro y hy
  rcases Finset.mem_insert.mp hy with rfl|hy
  ·rw [aW]
   exact s.region _ hx hc
  rw [dk _ hy]
  exact s.part _ hy
 ·intro y hy hy'
  rcases Finset.mem_insert.mp hy with rfl|hy
  ·rw [aW]
   exact s.b8 _ hy' hc
  rw [dk _ hy]
  exact s.lists _ hy hy'
 ·intro a ha z hz e
  rcases Finset.mem_insert.mp ha with rfl|ha'<;> rcases Finset.mem_insert.mp hz with rfl|hz'
  ·exact (e.ne rfl).elim
  ·rw [aW,dk _ hz']
   exact s.links _ hx _ hc _ hz' e
  ·rw [aW,dk _ ha']
   exact (s.links _ hx _ hc _ ha' e.symm).symm
  rw [dk _ ha',dk _ hz']
  exact s.adj _ ha' _ hz' e
 ·intro y hy w hw z hz h
  rcases Finset.mem_insert.mp hz with rfl|hz'
  ·rw [aW]
   simp only [D,if_pos h.symm,cM,Finset.mem_filter] at hw
   exact hw.2.symm
  rw [dk _ hz']
  exact s.links _ hy _ (ai _ hw) _ hz' h
 ·intro y hy
  rw [m2 hr]
  by_cases h:H.Adj x y
  ·simp only [D,if_pos h]
   exact b.rates.next (fG b.degree R y) (b.assignment.adjacent x hx y hy h).2.2
    (s.a9 _ hy) (he _ (d5.mpr ⟨hy,h⟩))
  simp only [D,if_neg h,add_zero]
  exact s.a9 _ hy
 intro i
 refine (s.e9 i).step (G:=G) (X:=b.X) hr (fun _ h=>(b.gr h).1) b.degree b.rates.dK
  ?_ (b.kG _) (b.iE _) (jb G (b.U (b.f x)) (b.U i))
  (v:=v) ?_ ?_ ?_
 ·intro z hz
  rw [← (b.gr hz).2]
  exact s.region z (b.gr hz).1
 ·intro y hy
  exact if_pos (d5.mp hy).2
 ·intro y hy hh
  exact if_neg (fun h=> hh (d5.mpr ⟨hy,h⟩))
 intro y hy
 rw [← (b.gr (Finset.mem_inter.mp hy).1).2]
 exact he _ (Finset.mem_inter.mp hy).2
end Ks.al
namespace Ks.al
variable {V W I:Type} [Fintype V] [Fintype W] [Fintype I]
 {H:SimpleGraph V} [DecidableRel H.Adj] {G:SimpleGraph W} [DecidableRel G.Adj]
 {x y z:V} {w v:W} {i:I} {R:Finset V} {C D:V→ Finset W} {g:V→ W}
variable {b:b7 H G I}
lemma bV.a1 (s:bV b R C g)
  {T:Finset W} (ht:T⊆b.U i):
  (T.card:ℝ)≤(T \ R.image g).card+((bl b.f R i).card:ℝ):=by
 have h:T∩R.image g⊆(bl b.f R i).image g:=by
  intro w hw
  obtain ⟨hw,hg⟩:=Finset.mem_inter.mp hw
  obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hg
  refine Finset.mem_image.mpr ⟨y,d4.mpr ⟨hy,?_⟩,rfl⟩
  exact by_contra fun hn=> Finset.disjoint_left.mp
   (b.parts.disjoint _ _ hn) (s.part _ hy) (ht hw)
 have h':=(Finset.card_le_card h).trans Finset.card_image_le
 exact_mod_cast (Finset.card_sdiff_add_card_inter T (R.image g)).symm.le.trans
  (Nat.add_le_add_left h' _)
lemma bV.oL (s:bV b R C g)
  (hr:R⊆b.A) (hx:x∈ b.A):b.τ*b.c≤((C x \ R.image g).card:ℝ):=by
 have hx':=b.assignment.sub hx
 have hu:=s.a1 (s.region x hx')
 have h₁:=(Nat.cast_le.mpr (Finset.card_le_card (iO hr))).trans
  (b.assignment.a4 (b.f x))
 have h₂:=b.rates.ak.trans (mul_le_of_le_one_left
  (iS b.rates.cc b.d).le b.rates.small)
 have h₃:=kS b.rates.cc b.rates.upper
  (show aq H x R≤ b.d from fG b.degree R x)
 have h₄:b.τ+b.γ≤ al.a9 b.p (aq H x R):=by
  linarith only [h₂,h₃,b.rates.initial,b.rates.free]
 linarith only [hu,h₁,s.a9 x hx',mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg (α:=ℝ) b.c)]
lemma bV.w2 (s:bV b R C g)
  (h:b.ρ*b.c≤((bl b.f (b.X \ R) i).card:ℝ)):
  b.ρ*b.c/2≤((b.U i \ R.image g).card:ℝ):=by
 have he:bl b.f (b.X \ R) i=bl b.f b.X i \ bl b.f R i:=by
  ext y
  simp only [d4,Finset.mem_sdiff]
  tauto
 rw [he] at h
 have hh:=congrArg (Nat.cast (R:=ℝ)) (Finset.card_sdiff_add_card_eq_card
  (iO (i:=i) (f:=b.f) s.sub))
 rw [Nat.cast_add] at hh
 linarith only [s.a1 (i:=i) (Finset.Subset.refl _),h,hh,b.assignment.aj i,
  Nat.cast_le (α:=ℝ) |>.mpr (b.parts.size i).1,
  mul_le_mul_of_nonneg_right b.bS (Nat.cast_nonneg (α:=ℝ) b.c)]
lemma bV.d6 (s:bV b R C g)
  (ha:b.A⊆R) (h:b.ρ*b.c≤((bl b.f (b.X \ R) i).card:ℝ)):
  ∃ x∈ b.X \ R,b.τ*b.c≤((C x \ R.image g).card:ℝ):=by
 have ai:bl b.f (b.X \ R) i⊆b.d6 i:=
  iO (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) ha)
 have hl (y) (hy:y∈ bl b.f (b.X \ R) i):
   C y⊆b.U i∧al.a9 b.p (aq H y R)*b.c≤((C y).card:ℝ):=by
  obtain ⟨hy',he⟩:=b.gr (ai hy)
  rw [← he]
  exact ⟨s.region _ hy',s.a9 _ hy'⟩
 obtain ⟨x,hx,hx'⟩:=b.rates.gM b.degree (s.e9 i)
  (b.kG i) (b.iE i) Finset.sdiff_subset (s.w2 h) ai h hl
 refine ⟨x,(d4.mp hx).1,hx'.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))⟩
 intro w hw
 obtain ⟨hw,hw'⟩:=Finset.mem_inter.mp hw
 exact Finset.mem_sdiff.mpr ⟨hw,(Finset.mem_sdiff.mp hw').2⟩
end Ks.al
namespace Ks.al
variable {V W I:Type} [Fintype V] [Fintype W] [Fintype I]
 {H:SimpleGraph V} [DecidableRel H.Adj] {G:SimpleGraph W} [DecidableRel G.Adj]
 {x y z:V} {w v:W} {i:I} {R:Finset V} {C D:V→ Finset W} {g:V→ W}
variable {b:b7 H G I}
lemma vD [Nonempty W] (b:b7 H G I):
  ∃ R C g,bV b R C g∧b.A⊆R∧
   ∀ i,((bl b.f (b.X \ R) i).card:ℝ)< b.ρ*b.c:=by
 let good (R:Finset V):=
  (R⊆b.A∨b.A⊆R)∧∃ C g,bV b R C g
 let sets:=Finset.univ.filter good
 have hm (R):R∈ sets↔good R:=by simp [sets]
 have h₀:∅∈ sets:=(hm _).mpr ⟨Or.inl (Finset.empty_subset _),b.start⟩
 obtain ⟨R,hr,bk⟩:=sets.exists_max_image Finset.card ⟨_,h₀⟩
 obtain ⟨ha,C,g,s⟩:=(hm _).mp hr
 have nk (x) (hx:x∈ b.X) (hr:x∉R)
   (h:insert x R⊆b.A∨b.A⊆insert x R)
   (hs:b.τ*b.c≤((C x \ R.image g).card:ℝ)):False:=by
  have hh:=bk _ ((hm _).mpr ⟨h,s.extend hx hr hs⟩)
  rw [Finset.card_insert_of_notMem hr] at hh
  omega
 have ha':b.A⊆R:=by
  intro x hx
  by_contra hr
  have h:=ha.resolve_right (fun h=> hr (h hx))
  exact nk x (b.assignment.sub hx) hr (Or.inl (Finset.insert_subset hx h)) (s.oL h hx)
 refine ⟨R,C,g,s,ha',?_⟩
 intro i
 by_contra! hi
 obtain ⟨x,hx,hs⟩:=s.d6 ha' hi
 obtain ⟨hx,hr⟩:=Finset.mem_sdiff.mp hx
 exact nk x hx hr (Or.inr (ha'.trans (Finset.subset_insert _ _))) hs
lemma oP [Nonempty W] (b:b7 H G I):
  ∃ R:Finset V,∃ g:V→ W,R⊆b.X∧b.A⊆R∧Set.InjOn g R∧
   (∀y∈ R,g y∈ b.U (b.f y))∧(∀y∈ b.A,g y∈ b.L y)∧
   (∀x∈ R,∀ y∈ R,H.Adj x y→ G.Adj (g x) (g y))∧
   ((b.X \ R).card:ℝ)≤ b.ρ*Fintype.card W:=by
 obtain ⟨R,C,g,s,ha,hb⟩:=vD b
 refine ⟨R,g,s.sub,ha,s.inj,s.part,fun y hy=> s.lists y (ha hy) hy,s.adj,?_⟩
 have hh:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>(hb i).le
 rw [← Nat.cast_sum,xf,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
  mul_left_comm,← Nat.cast_mul] at hh
 exact hh.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr b.parts.total) b.rates.fraction.le)
end Ks.al
namespace Kb
open al
variable {V W:Type} [Fintype V] [Fintype W]
 {H:SimpleGraph V} [DecidableRel H.Adj] {G:SimpleGraph W} [DecidableRel G.Adj]
 {X S T:Finset V} {B:Finset W} {f:V→ W} {x y:V} {w:W}
 {d n M J Z r t a k:ℕ} {γ p ε δ η ρ:ℝ}
lemma p7 (b:bO d Z J M r δ) (hz:0< Z)
  (rate:e4 d δ p) (h:ee d M t p γ)
  (hγ:0<γ) (hγ':γ≤1/4) (uT:γ≤ a9 p d/2)
  (hρ:0<ρ) (hρ':ρ≤1):
  ∃ N:ℕ,∀ (V W:Type) [Fintype V] [Fintype W],
   ∀ (H:SimpleGraph V) (G:SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj]
    (S:Finset V) (L:V→ Finset W),
   N≤ Fintype.card V→ Fintype.card W=Fintype.card V - S.card→
   H.maxDegree≤ d→ Fintype.card V≤ Z*(aC d H).card→
   t*S.card≤ Fintype.card V→
   (∀x B,ae G x B≤ b5 d (Fintype.card V))→
   eZ H S L d (Fintype.card V)→
   ∃ T:Finset V,∃ g:V→ W,T⊆Finset.univ \ S∧Set.InjOn g T∧
    (∀x∈ a4 H S,g x∈ L x)∧
    (∀x∈ T,∀ y∈ T,H.Adj x y→ G.Adj (g x) (g y))∧
    (((Finset.univ \ S) \ T).card:ℝ)≤ρ*Fintype.card W:=by
 have hp:=rate.pos
 obtain ⟨τ,ζ,ε,C,hC⟩:=p8 d hp (by linarith only [rate.small]) uT hρ hρ'
 let η:=min (ρ/4) (p/4)
 have hη:0<η:=by unfold η; positivity
 have he:2*η≤ρ/2:=by linarith only [show η≤ρ/4 from min_le_left _ _]
 obtain ⟨N,hn⟩:=oI b hz rate h hγ hγ' (hC C le_rfl).regular
  hη (min_le_right _ _) C
 refine ⟨N,?_⟩
 intro V W _ _ H G _ _ S L hV hW hd hf hs hm hl
 obtain ⟨I,inst,ne,U,c,f,hc,hu,ha⟩:=hn V W H G S L hV hW hd hf hs hm hl
 obtain ⟨i⟩:=ne
 obtain ⟨w,_⟩:=Finset.card_pos.mp (hu.pos.trans_le (hu.size i).1)
 let _:Nonempty W:=⟨w⟩
 let e:b7 H G I:=
  ⟨U,Finset.univ \ S,a4 H S,L,f,d,c,p,γ,ρ,τ,ζ,ε,η,2*η,hd,hu,ha,hC c hc,he⟩
 obtain ⟨T,g,ht,_,hi,_,ha',hg,hh⟩:=oP e
 exact ⟨T,g,ht,hi,ha',hg,hh⟩
end Kb
namespace Kb
open al
lemma vX {d Z:ℕ} (hd:2≤ d) (hz:0< Z):kZ d Z:=by
 obtain ⟨J,M,r,δ,b⟩:=o0 d Z
 obtain ⟨p,hp⟩:=wZ (by omega:0< d) b.pos (by linarith only [b.tiny])
 let γ:=a9 p d/4
 have hw:=iS hp.pos d
 have hγ:0<γ:=by unfold γ;positivity
 have hγ':γ≤1/4:=div_le_div_of_nonneg_right
  (ou hp.pos (by linarith only [hp.small]) d) (by norm_num)
 obtain ⟨t,ht⟩:=u2 d M hp.pos hγ
 refine ⟨t,?_⟩
 intro a ha
 have ha':1≤(a:ℝ):=by exact_mod_cast ha
 obtain ⟨N,hN⟩:=p7 b hz hp ht hγ hγ' (by unfold γ; linarith only [hw])
  (by positivity:0<1/(a:ℝ)) ((div_le_iff₀ (by positivity)).mpr (by simpa using ha'))
 refine ⟨N,?_⟩
 intro n hn V W _ _ hv hw H G _ _ hH hG hf S f s hs
 subst n
 let B:=Finset.univ \ S.image f
 have hb:Fintype.card ↥B=Fintype.card V - S.card:=
  (Fintype.card_coe B).trans (s.qE hw)
 have hd':bU d (Fintype.card W) G:=hw.symm ▸ hG
 have hm (x:↥B) (U:Finset ↥B):
   ae (G.induce (B:Set W)) x U≤ b5 d (Fintype.card V):=
  (hd'.u0 B x U).trans_eq (congrArg (b5 d) hw)
 have hl:eZ H S (fR H G S f B) d (Fintype.card V):=by
  rw [← hw]
  exact hd'.k7 S f B
 obtain ⟨T,g,hu,hi,hh,he,hr⟩:=hN V ↥B H (G.induce (B:Set W)) S _
  hn hb hH hf hs hm hl
 obtain ⟨j,hj,hj'⟩:=s.join (B:=B) Finset.disjoint_sdiff hu hi hh he
 exact ⟨S∪T,Finset.subset_union_left,j,hj,hj',vi ha S T (by omega) hr⟩
lemma many (d:ℕ) (hd:2≤ d):Many d:=
 vy fun _ hz=> vX hd hz
end Kb
namespace Kp
lemma kimLiu13:KimLiu13:=
 Kb.kimLiu13_of_cases Kb.few Kb.many
end Kp

end


-- Use K = 3. The minimum of the two degrees is bounded by the first degree.
-- On a common vertex type the packing bijection is precisely a permutation.
theorem OMA.solution : type_of% @BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjecture.variants.maxDegree_three_large_n := by
  obtain ⟨k, hk⟩ := Kp.kimLiu13 3
  refine ⟨k, ?_⟩
  intro V _ _ G F _ _ hv hg h
  exact hk _ hv V V rfl rfl G F (le_trans (min_le_left _ _) hg) h
