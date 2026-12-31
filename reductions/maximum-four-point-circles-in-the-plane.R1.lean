import OMAStatements.S_maximum_four_point_circles_in_the_plane
import Mathlib.Algebra.BigOperators.Fin

/- SPDX-License-Identifier: MIT -/
namespace OMA.R_maximum_four_point_circles_in_the_plane_R1

open OMA.S_maximum_four_point_circles_in_the_plane (Attainable)

/-- The ellipse attains 55. A larger family would give two ordered
projection types among at least 56 four-point planes. -/
def H1 : Prop :=
  Attainable 55 ∧
  (∀ k:ℕ, Attainable k→
   55 < k→ ∀ Q:Prop,
   (let I:=Fin 13
    let V:=ℝ×ℝ×ℝ×ℝ
    let C:=fun {n:Nat} (p:Fin n→ Prop) =>
      (@Finset.filter _ p (fun i => Classical.propDecidable (p i)) Finset.univ).card
    ∀ (P:I→ V) (i j:I),
    let M:=fun (n:V) u =>
      n.1*(P u).1+n.2.1*(P u).2.1+n.2.2.1*(P u).2.2.1+n.2.2.2*(P u).2.2.2=0
    (∀ a b c, (a≠b ∧ a≠c ∧ b≠c)→ ∃ n, M n a ∧ M n b ∧ ¬M n c)→
    i≠j→
    let E:=fun S:I→ Prop => C S=4 ∧ ∃ n:V, n≠(0,0,0,0) ∧ ∀ u, M n u ↔ S u
    ∀ (m:Nat) (s:I→ Fin m→ Prop),
    (∀ t, E (fun u => s u t))→
    (∀ t v, (∀ u, s u t ↔ s u v)→ t=v)→
    (∀ S, E S→ ∃ t, ∀ u, s u t ↔ S u)→
    let U:=([0x9ab78956b45836834726725924a23b16915714b13a08a046035012,0x58947945636935734827826a23b17a16814b12508a06705b024013,0x79a67856949b38934528a25724623b16a15b1481370ab058047036012,0x9ab67858946937934527a25624823b16a15714b13808a05b047036012,0x7ab69a56848b46737936b34525723a18915b14a126078059024013,0x89b79a6ab67858a46937b34525924723615614813a05704b038012,0x78968b67a59a49b4583ab35734626924718a15612307b038025014,0x89b79a6ab57846845936735a34b26924718a15612307b038025014,0x78a68967b59a49b4563ab35834727923616a14812508b057024013,0x89a7ab69b56846745937835a34b27923616a14812508b057024013,0x79a58947b46837835626a25724923b16714513a08a06905b034012,0x57856948947b38a36727926a24523b17a14613509a06805b034012,0x89a67956847b45937834626a25723b17a13512405b04803a029016,0x67a59a56848a46945738937b2ab27823417913512608b036025014,0x89a57856a47936835934b28b24623719b16714512a069048025013,0x59a57848a46937936828926724523b18b16a14713507a056034012,0x69a67858947b37a35634828b25724617914513b12a08a05b049023016]:List Nat)
    let A:=fun i (r:Nat) =>
      let n:Nat:=if r < 2^216 then 18 else 19
      C (s i)=n ∧ ∃ f:Fin 12→ I, Function.Injective f ∧ (∀ u, f u≠i) ∧ ∀ a:Nat, a<n→
        let d:=fun b:Nat => f (Fin.ofNat 12 ((r >>> (12*a+b))%16))
        E (fun u => u=i ∨ u=d 8 ∨ u=d 4 ∨ u=d 0)
    ∀ x y:Nat, x≤y→ y<17→ A i U[x]!→ A j U[y]!→ 56 ≤ m→ Q)→ Q)

/- The first group combines both small diagonal blocks. The second
pairs a rank below 4 with one at least 4. The third has first rank
at least 4 and second rank at least 9. -/
def H2 : Prop :=
  let I:=Fin 13
  let V:=ℝ × ℝ × ℝ × ℝ
  let C:=fun {n:Nat} (p:Fin n→ Prop) =>
    (@Finset.filter _ p (fun i => Classical.propDecidable (p i)) Finset.univ).card
  ∀ (P:I→ V) (i j:I),
  let M:=fun (n:V) u =>
    n.1*(P u).1+n.2.1*(P u).2.1+n.2.2.1*(P u).2.2.1+n.2.2.2*(P u).2.2.2 = 0
  (∀ a b c,(a ≠ b ∧ a ≠ c ∧ b ≠ c)→ ∃ n, M n a ∧ M n b ∧ ¬M n c) →
  i ≠ j →
  let E:=fun S:I→ Prop => C S = 4 ∧ ∃ n:V, n ≠ (0,0,0,0) ∧ ∀ u, M n u ↔ S u
  ∀ (m:Nat) (s:I→ Fin m→ Prop),
  (∀ t, E (fun u => s u t)) →
  (∀ t v,(∀ u, s u t ↔ s u v)→ t = v) →
  (∀ S, E S→ ∃ t, ∀ u, s u t ↔ S u) →
  let U:=([0x9ab78956b45836834726725924a23b16915714b13a08a046035012,0x58947945636935734827826a23b17a16814b12508a06705b024013,0x79a67856949b38934528a25724623b16a15b1481370ab058047036012,0x9ab67858946937934527a25624823b16a15714b13808a05b047036012,0x7ab69a56848b46737936b34525723a18915b14a126078059024013,0x89b79a6ab67858a46937b34525924723615614813a05704b038012,0x78968b67a59a49b4583ab35734626924718a15612307b038025014,0x89b79a6ab57846845936735a34b26924718a15612307b038025014,0x78a68967b59a49b4563ab35834727923616a14812508b057024013,0x89a7ab69b56846745937835a34b27923616a14812508b057024013,0x79a58947b46837835626a25724923b16714513a08a06905b034012,0x57856948947b38a36727926a24523b17a14613509a06805b034012,0x89a67956847b45937834626a25723b17a13512405b04803a029016,0x67a59a56848a46945738937b2ab27823417913512608b036025014,0x89a57856a47936835934b28b24623719b16714512a069048025013,0x59a57848a46937936828926724523b18b16a14713507a056034012,0x69a67858947b37a35634828b25724617914513b12a08a05b049023016]:List Nat)
  let A:=fun i (r:Nat) =>
    let n:Nat:=if r < 2^216 then 18 else 19
    C (s i) = n ∧ ∃ f:Fin 12→ I, Function.Injective f ∧ (∀ u, f u ≠ i) ∧ ∀ a:Nat, a<n →
      let d:=fun b:Nat => f (Fin.ofNat 12 ((r >>> (12*a+b))%16))
      E (fun u => u=i ∨ u=d 8 ∨ u=d 4 ∨ u=d 0)
  ∀ x y:Nat, x≤y→ y<17→ x∈[0,1,2,3,4,5,6,7,8]→ y∈(if x<4 then [0,1,2,3] else [4,5,6,7,8])→ A i U[x]!→ A j U[y]!→ m ≤ 53

def H3 : Prop :=
  let I:=Fin 13
  let V:=ℝ × ℝ × ℝ × ℝ
  let C:=fun {n:Nat} (p:Fin n→ Prop) =>
    (@Finset.filter _ p (fun i => Classical.propDecidable (p i)) Finset.univ).card
  ∀ (P:I→ V) (i j:I),
  let M:=fun (n:V) u =>
    n.1*(P u).1+n.2.1*(P u).2.1+n.2.2.1*(P u).2.2.1+n.2.2.2*(P u).2.2.2 = 0
  (∀ a b c,(a ≠ b ∧ a ≠ c ∧ b ≠ c)→ ∃ n, M n a ∧ M n b ∧ ¬M n c) →
  i ≠ j →
  let E:=fun S:I→ Prop => C S = 4 ∧ ∃ n:V, n ≠ (0,0,0,0) ∧ ∀ u, M n u ↔ S u
  ∀ (m:Nat) (s:I→ Fin m→ Prop),
  (∀ t, E (fun u => s u t)) →
  (∀ t v,(∀ u, s u t ↔ s u v)→ t = v) →
  (∀ S, E S→ ∃ t, ∀ u, s u t ↔ S u) →
  let U:=([0x9ab78956b45836834726725924a23b16915714b13a08a046035012,0x58947945636935734827826a23b17a16814b12508a06705b024013,0x79a67856949b38934528a25724623b16a15b1481370ab058047036012,0x9ab67858946937934527a25624823b16a15714b13808a05b047036012,0x7ab69a56848b46737936b34525723a18915b14a126078059024013,0x89b79a6ab67858a46937b34525924723615614813a05704b038012,0x78968b67a59a49b4583ab35734626924718a15612307b038025014,0x89b79a6ab57846845936735a34b26924718a15612307b038025014,0x78a68967b59a49b4563ab35834727923616a14812508b057024013,0x89a7ab69b56846745937835a34b27923616a14812508b057024013,0x79a58947b46837835626a25724923b16714513a08a06905b034012,0x57856948947b38a36727926a24523b17a14613509a06805b034012,0x89a67956847b45937834626a25723b17a13512405b04803a029016,0x67a59a56848a46945738937b2ab27823417913512608b036025014,0x89a57856a47936835934b28b24623719b16714512a069048025013,0x59a57848a46937936828926724523b18b16a14713507a056034012,0x69a67858947b37a35634828b25724617914513b12a08a05b049023016]:List Nat)
  let A:=fun i (r:Nat) =>
    let n:Nat:=if r < 2^216 then 18 else 19
    C (s i) = n ∧ ∃ f:Fin 12→ I, Function.Injective f ∧ (∀ u, f u ≠ i) ∧ ∀ a:Nat, a<n →
      let d:=fun b:Nat => f (Fin.ofNat 12 ((r >>> (12*a+b))%16))
      E (fun u => u=i ∨ u=d 8 ∨ u=d 4 ∨ u=d 0)
  ∀ x y:Nat, x≤y→ y<17→ x∈[0,1,2,3]→ y∈[4,5,6,7,8,9,10,11,12,13,14,15,16]→ A i U[x]!→ A j U[y]!→ m ≤ 53

def H4 : Prop :=
  let I:=Fin 13
  let V:=ℝ × ℝ × ℝ × ℝ
  let C:=fun {n:Nat} (p:Fin n→ Prop) =>
    (@Finset.filter _ p (fun i => Classical.propDecidable (p i)) Finset.univ).card
  ∀ (P:I→ V) (i j:I),
  let M:=fun (n:V) u =>
    n.1*(P u).1+n.2.1*(P u).2.1+n.2.2.1*(P u).2.2.1+n.2.2.2*(P u).2.2.2 = 0
  (∀ a b c,(a ≠ b ∧ a ≠ c ∧ b ≠ c)→ ∃ n, M n a ∧ M n b ∧ ¬M n c) →
  i ≠ j →
  let E:=fun S:I→ Prop => C S = 4 ∧ ∃ n:V, n ≠ (0,0,0,0) ∧ ∀ u, M n u ↔ S u
  ∀ (m:Nat) (s:I→ Fin m→ Prop),
  (∀ t, E (fun u => s u t)) →
  (∀ t v,(∀ u, s u t ↔ s u v)→ t = v) →
  (∀ S, E S→ ∃ t, ∀ u, s u t ↔ S u) →
  let U:=([0x9ab78956b45836834726725924a23b16915714b13a08a046035012,0x58947945636935734827826a23b17a16814b12508a06705b024013,0x79a67856949b38934528a25724623b16a15b1481370ab058047036012,0x9ab67858946937934527a25624823b16a15714b13808a05b047036012,0x7ab69a56848b46737936b34525723a18915b14a126078059024013,0x89b79a6ab67858a46937b34525924723615614813a05704b038012,0x78968b67a59a49b4583ab35734626924718a15612307b038025014,0x89b79a6ab57846845936735a34b26924718a15612307b038025014,0x78a68967b59a49b4563ab35834727923616a14812508b057024013,0x89a7ab69b56846745937835a34b27923616a14812508b057024013,0x79a58947b46837835626a25724923b16714513a08a06905b034012,0x57856948947b38a36727926a24523b17a14613509a06805b034012,0x89a67956847b45937834626a25723b17a13512405b04803a029016,0x67a59a56848a46945738937b2ab27823417913512608b036025014,0x89a57856a47936835934b28b24623719b16714512a069048025013,0x59a57848a46937936828926724523b18b16a14713507a056034012,0x69a67858947b37a35634828b25724617914513b12a08a05b049023016]:List Nat)
  let A:=fun i (r:Nat) =>
    let n:Nat:=if r < 2^216 then 18 else 19
    C (s i) = n ∧ ∃ f:Fin 12→ I, Function.Injective f ∧ (∀ u, f u ≠ i) ∧ ∀ a:Nat, a<n →
      let d:=fun b:Nat => f (Fin.ofNat 12 ((r >>> (12*a+b))%16))
      E (fun u => u=i ∨ u=d 8 ∨ u=d 4 ∨ u=d 0)
  ∀ x y:Nat, x≤y→ y<17→ x∈[4,5,6,7,8,9,10,11,12,13,14,15,16]→ y∈[9,10,11,12,13,14,15,16]→ A i U[x]!→ A j U[y]!→ m ≤ 53

lemma cover : ∀ x ∈ List.range 17, ∀ y ∈ List.range 17, x ≤ y →
        (x ∈ [0,1,2,3,4,5,6,7,8] ∧ y ∈ (if x<4 then [0,1,2,3] else [4,5,6,7,8])) ∨
        (x ∈ [0,1,2,3] ∧ y ∈ [4,5,6,7,8,9,10,11,12,13,14,15,16]) ∨
        (x ∈ [4,5,6,7,8,9,10,11,12,13,14,15,16] ∧ y ∈ [9,10,11,12,13,14,15,16]) := by
  set_option maxRecDepth 4096 in
    set_option maxHeartbeats 5000000 in
      set_option synthInstance.maxSize 512 in
        set_option synthInstance.maxHeartbeats 500000 in
          decide +kernel

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_maximum_four_point_circles_in_the_plane.main := by
  intro geom lowBlock mixedBlock highBlock
  obtain ⟨lower, marked⟩ := geom
  refine ⟨lower, fun {tally} h => ?_⟩
  by_cases low : tally ≤ 55
  · exact low
  refine marked tally h (by omega) (tally ≤ 55)
    (fun P i j hl hne m s hs hd hf x y hxy hy hi hj h56 => ?_)
  suffices bound : m ≤ 53 by omega
  have hx := Nat.lt_of_le_of_lt hxy hy
  rcases cover x (List.mem_range.mpr hx) y (List.mem_range.mpr hy) hxy with
    ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact lowBlock P i j hl hne m s hs hd hf x y hxy hy ha hb hi hj
  · exact mixedBlock P i j hl hne m s hs hd hf x y hxy hy ha hb hi hj
  · exact highBlock P i j hl hne m s hs hd hf x y hxy hy ha hb hi hj

end OMA.R_maximum_four_point_circles_in_the_plane_R1
