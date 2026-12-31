import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

namespace Cert_R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4
open Finset SimpleGraph
open private Key Batch Refutes cubeSat sat SatList sat_append validCl formula
  clause clause_pos clause_neg loadTree loadTree_all runSteps BitStream.mk batch_cons empty_batch
  selectK cliqueClauses positiveCo negativeCo eList wDegree mWord edgeVar baseGroups baseClauses
  symAppend permsFor span lowerClauses auxGroup aRange bRange mRange rRange leftTail
  allPairs pinnedClauses wEdge pairVars from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
open OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1 (runSteps_sound)
private def unitClause (v : Nat × Bool) : Nat × Nat :=
  if v.2 then clause [v.1] [] else clause [] [v.1]

private theorem sat_units {f : Nat → Bool} {cube : List (Nat × Bool)} (h : cubeSat f cube) :
    SatList f (cube.map unitClause) := by
  intro c hc
  obtain ⟨⟨v,b⟩, hv, rfl⟩ := List.mem_map.mp hc
  cases b with
  | false => exact clause_neg List.mem_cons_self (h _ hv)
  | true => exact clause_pos List.mem_cons_self (h _ hv)

private def unpack17Aux : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | k + 1, w, acc =>
    let v := w % 131072
    if v = 0 then acc
    else unpack17Aux k (w >>> 17) ((v - 1) :: acc)

private def unpack17 (ws : List Nat) : List Nat :=
  (ws.foldl (fun acc w => unpack17Aux 8 w acc) []).reverse

private def selectAt : Nat → List Nat → Nat → Option (List Nat)
  | 0, _, i => if i = 0 then some [] else none
  | _+1, [], _ => none
  | k+1, x::xs, i =>
    let cut := Nat.fast_choose xs.length k
    if i < cut then (selectAt k xs i).map (x :: ·)
    else selectAt (k+1) xs (i-cut)

private theorem selectAt_mem {k : Nat} {xs s : List Nat} {i : Nat}
    (h : selectAt k xs i = some s) : s ∈ selectK k xs := by
  induction xs generalizing k i s with
  | nil =>
    cases k with
    | zero => by_cases e : i = 0 <;> simp_all [selectAt, selectK]
    | succ k => simp [selectAt] at h
  | cons x xs ih =>
    cases k with
    | zero => by_cases e : i = 0 <;> simp_all [selectAt, selectK]
    | succ k =>
      by_cases e : i < Nat.fast_choose xs.length k
      · simp only [selectAt, if_pos e] at h
        cases he : selectAt k xs i with
        | none => simp [he] at h
        | some t =>
          have ht : s = x :: t := by simpa [he, eq_comm] using h
          subst s
          exact List.mem_append_left _ (List.mem_map.mpr ⟨t, ih he, rfl⟩)
      · simp only [selectAt, if_neg e] at h
        exact List.mem_append_right _ (ih h)

private inductive ClauseGroup
  | raw (l : List (Nat × Nat))
  | pick (k : Nat) (xs : List Nat) (f : List Nat → Nat × Nat)

private def ClauseGroup.materialize : ClauseGroup → List (Nat × Nat)
  | .raw l => l
  | .pick k xs f => (selectK k xs).map f

private def ClauseGroup.size : ClauseGroup → Nat
  | .raw l => l.length
  | .pick k xs _ => Nat.fast_choose xs.length k

private def ClauseGroup.read (g : ClauseGroup) (i : Nat) : Option (Nat × Nat) :=
  match g with
  | .raw l => l[i]?
  | .pick k xs f => (selectAt k xs i).map f

private theorem ClauseGroup.read_mem {g : ClauseGroup} {i : Nat} {c : Nat × Nat}
    (h : g.read i = some c) : c ∈ g.materialize := by
  cases g with
  | raw l => exact List.mem_of_getElem? h
  | pick k xs f =>
    rw [ClauseGroup.read] at h
    cases hs : selectAt k xs i with
    | none => simp [hs] at h
    | some s =>
      unfold ClauseGroup.materialize
      exact List.mem_map.mpr ⟨s, selectAt_mem hs, by simpa [hs] using h⟩

private def cliqueGroup (xs : List Nat) (k : Nat) (yes : Bool) : ClauseGroup :=
  .pick k xs (fun s => if yes then clause (pairVars s) [] else clause [] (pairVars s))

private def positiveGroup (u k : Nat) (xs : List Nat) : ClauseGroup :=
  .pick k xs (fun s => clause (eList u s) [])

private def negativeGroup (u k : Nat) (xs : List Nat) : ClauseGroup :=
  .pick k xs (fun s => clause [] (eList u s))

private def graphGroups (a b : Nat) : List ClauseGroup :=
  let auxA := auxGroup 10 a 8 bRange aRange 276
  let auxB := auxGroup 17 b 7 aRange bRange auxA.2
  [cliqueGroup (List.range 24) 4 false, cliqueGroup (List.range 24) 5 true,
   cliqueGroup rRange 4 true, .raw [clause [edgeVar 0 1] []],
   .raw ((eList 0 mRange).map (fun v => clause [] [v])),
   .raw (pinnedClauses 2 8 mWord),
   .raw (((allPairs mRange).filter (fun (i, j) => wEdge mWord (i - 2) (j - 2))).map
     (fun (i, j) => clause [] [edgeVar 1 i, edgeVar 1 j])),
   negativeGroup 1 4 mRange,
   .raw ((eList 0 aRange).map (fun v => clause [v] [])),
   .raw ((eList 0 bRange).map (fun v => clause [] [v])),
   .raw (pinnedClauses 10 7 a), .raw (pinnedClauses 17 7 b), negativeGroup 1 4 aRange] ++
   bRange.map (fun u => positiveGroup u 8 leftTail) ++
   aRange.flatMap (fun u => [.raw [clause (eList u leftTail) []], negativeGroup u 8 leftTail]) ++
   leftTail.map (fun v => negativeGroup v 9 rRange) ++
   mRange.flatMap (fun u =>
     let d := wDegree 8 mWord (u - 2)
     [positiveGroup u (15 - (6 - d)) rRange,
      .pick (15 - (7 - d)) rRange (fun s => clause (edgeVar 1 u :: eList u s) [])]) ++
   [.raw (lowerClauses aRange 10 a bRange), .raw (lowerClauses bRange 17 b aRange),
    .raw auxA.1, .raw auxB.1, .raw (mRange.map (fun v => clause (eList v bRange) [])),
    .raw (((allPairs mRange).filter (fun (i, j) => wEdge mWord (i - 2) (j - 2))).flatMap (fun (i,j) =>
      (selectK 4 aRange ++ selectK 4 bRange).map (fun xs => clause [] (eList i xs ++ eList j xs))))]

private theorem graphGroups_materialize (a b : Nat) :
    (graphGroups a b).flatMap ClauseGroup.materialize = (baseClauses a b).1 := by
  simp only [graphGroups, baseClauses, baseGroups, List.flatten_cons, List.flatten_nil, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.flatMap_map, List.flatMap_assoc, ClauseGroup.materialize, cliqueGroup, cliqueClauses,
    positiveGroup, positiveCo, negativeGroup, negativeCo, List.append_nil, List.singleton_append, List.cons_append, List.nil_append, List.append_assoc]

private def sparseCoreFrom (offset : Nat) (indices : List Nat) :
    List ClauseGroup → List (Nat × Nat)
  | [] => []
  | g :: gs =>
    let stop := offset + g.size
    let before := indices.takeWhile (· < stop)
    let rest := indices.dropWhile (· < stop)
    (before.filterMap (fun i => g.read (i - offset))) ++ sparseCoreFrom stop rest gs

private def sparseCore (indices : List Nat) (groups : List ClauseGroup) : List (Nat × Nat) :=
  sparseCoreFrom 0 indices groups

private theorem sparseCoreFrom_mem {c : Nat × Nat} {i : Nat} {indices : List Nat}
    {groups : List ClauseGroup} (h : c ∈ sparseCoreFrom i indices groups) :
    c ∈ groups.flatMap ClauseGroup.materialize := by
  induction groups generalizing i indices with
  | nil => simp [sparseCoreFrom] at h
  | cons g gs ih =>
    simp only [sparseCoreFrom, List.mem_append] at h
    rw [List.flatMap_cons]
    rcases h with h | h
    · obtain ⟨_, _, hr⟩ := List.mem_filterMap.mp h
      exact List.mem_append_left _ (ClauseGroup.read_mem hr)
    · exact List.mem_append_right _ (ih h)

private theorem sparseCore_mem {c : Nat × Nat} {indices : List Nat} {groups : List ClauseGroup}
    (h : c ∈ sparseCore indices groups) : c ∈ groups.flatMap ClauseGroup.materialize :=
  sparseCoreFrom_mem h

private def keyGroups (key : Key) : List ClauseGroup :=
  graphGroups key.1 key.2.1 ++
    [.raw (symAppend (permsFor key.1 key.2.1) (baseClauses key.1 key.2.1).2),
     .raw (key.2.2.map unitClause)]

private theorem keyGroups_eq (key : Key) :
    (keyGroups key).flatMap ClauseGroup.materialize =
      formula key.1 key.2.1 ++ key.2.2.map unitClause := by
  simp only [keyGroups, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    ClauseGroup.materialize, graphGroups_materialize, List.append_nil, formula, List.append_assoc]

private def replayCore (key : Key) (encoded : List Nat) : List (Nat × Nat) :=
  sparseCore (unpack17 encoded) (keyGroups key)

private theorem mem_replayCore {key : Key} {encoded : List Nat} {c : Nat × Nat}
    (h : c ∈ replayCore key encoded) : c ∈ formula key.1 key.2.1 ++ key.2.2.map unitClause := by
  rw [← keyGroups_eq]
  exact sparseCore_mem h

private structure Certificate where
  depth : Nat
  bits : Nat
  mask : Nat
  width : Nat
  steps : Nat
  fuel : Nat
  used : List Nat
  chunks : List Nat

private def check (key : Key) (c : Certificate) : Bool :=
  let core := replayCore key c.used
  core.all (fun p => decide (p.1 &&& p.2 = 0)) &&
    match loadTree c.depth core with
    | none => false
    | some t => runSteps c.bits c.mask c.width t (BitStream.mk 0 0 c.chunks) c.steps c.fuel

private theorem check_sound {key : Key} {c : Certificate} (hc : check key c = true) : Refutes key := by
  intro f hf hU
  let core := replayCore key c.used
  change (core.all (fun p => decide (p.1 &&& p.2 = 0)) &&
    (match loadTree c.depth core with
      | none => false
      | some t => runSteps c.bits c.mask c.width t (BitStream.mk 0 0 c.chunks) c.steps c.fuel)) = true at hc
  rw [Bool.and_eq_true] at hc
  have hcore : ∀ p ∈ core, validCl f p := by
    intro p hp
    refine ⟨of_decide_eq_true (List.all_eq_true.mp hc.1 p hp), ?_⟩
    exact sat_append hf (sat_units hU) p (mem_replayCore hp)
  have hr := hc.2
  change (match loadTree c.depth core with
    | none => false
    | some t => runSteps c.bits c.mask c.width t (BitStream.mk 0 0 c.chunks) c.steps c.fuel) = true at hr
  cases hload : loadTree c.depth core with
  | none => simp [hload] at hr
  | some t =>
    rw [hload] at hr
    exact runSteps_sound c.steps t _ c.fuel (loadTree_all hcore hload) hr

private def keys : List Key := [
  (483585, 1557936, []),
  (746529, 1560480, []),
  (746529, 1304496, []),
  (483585, 1564320, []),
  (483585, 913312, []),
  (483585, 1816224, []),
  (746529, 1542064, []),
  (746529, 642976, []),
  (746529, 1820592, []),
  (746529, 1816224, []),
  (483585, 1820592, []),
  (746529, 515744, []),
  (746529, 1547936, []),
  (483585, 1304496, []),
  (746529, 1568672, []),
  (746529, 1285792, []),
  (746529, 2086560, []),
  (483585, 1552288, []),
  (746529, 1421216, []),
  (483585, 1820080, []),
  (746529, 1566128, []),
  (746529, 1041840, []),
  (483585, 1560480, []),
  (483585, 1046176, []),
  (483585, 1047712, []),
  (483585, 1421216, []),
  (483585, 1547936, []),
  (746529, 1552288, []),
  (483585, 1029792, []),
  (483585, 1568672, []),
  (483585, 1040032, []),
  (746529, 1047712, []),
  (483585, 1023648, []),
  (483585, 2072224, []),
  (746529, 2072224, []),
  (746529, 1029792, []),
  (746529, 1046176, []),
  (746529, 1033648, []),
  (483585, 2086560, []),
  (746529, 2090416, []),
  (483585, 2082224, []),
  (483585, 1033648, []),
  (746529, 2065840, []),
  (483585, 2090416, []),
  (746529, 2082224, []),
  (483585, 2065840, [])
]
private def c_0_0 : List Nat := [
  0x552e552b358b4d58d95f3e5cc4a291249a1c86001badb72385bcda6ab519aa967b381e1034c2c00ac59ae55cb563aa962d656aa568d066b6d74f93139894e8753b5dcf02799c250a,
  0x602b188a95aacda6ae7cb98945231070405d7500158b159ae554cd6eae98eb5572ad7ea95a2c9a6ad6cb01f26273129d0ea76bb8a4f08542e18133295840e8002b568bf66ae164ab,
  0x6a3555ad3592d152bf55b95b2d86eb0dc0dc6d339a4cf6daddc8e16f2b18caa5eae5a0b07cc2dd456733a0f90c0d9389435171c520081b9c8e20063ab564b45faad9ab15caa97cd9,
  0x592fd56ba553519ab46aab188a95aacda6e56cb61c2bb70371b4ce6933dc8dd6db796eae65ab592c7682c1f30b86399d07c751582a66310e4e25d1e8613e921f0292662002cd62cd,
  0x70ad9a8aa5e335c0dc6d3395ed267b95b2d8733a0f8f93113c370c33850cc4e01814f0a52019800aa55afd52b45934dc2ba6d355a8cd56b3d9ce6741f1f30b863a8ac1531270c400,
  0x6b2a568d05d385bcda6ab3dc8db662f15ac855b057ed357b756ed96135160aa5eb399ae67c949d07c271889e670a06d390c1c998ee8104894f452002e968ad682c552d66ab79c8dd,
  0x3989c18a85310c9600662a97abc69ac1bae15b381b8d26d355a8cd57b3d9ce56cb60c477018154aa42018800dd70addc0dc69369aad466ac19ece72b65b009062a14c433100164b1,
  0x6135156a9593399a071295cce0070371a4da6ab519ab067b39cad96c2a14c433300170b255aa566b15f2b18caa5eae5a6dd613856ee06e349b4d56a33560cf67395b2d83111c961d,
  0x3519cd6562a566d066b91badb2f1806c36002ddbac26a335cad96c381b8da673499ee470b797eb456aa970a9592c5a0ab6dae8200c3309ca6677e95c5487161549012338016ed9,
  0x632e598aa5eaf1a6b06cad9b4d56a33d9ce16f391badb6b2bd56c16833420622599ce6770295dfafe00c0108a4161050a4b003657cd46735956a9593419ae46eb6c6c1c2b9645657,
  0xc014883210ad0a5e003657cd567b5958a959b419ae470b78b01c2f9806e1c003559ed655aa564d066b91c2de2c164585800355a8cd70371b4ce54b499ee56cb60d26b0715c00ac,
  0x78701307039604aff8340203030e001b2b77e81c0e006db9158c65cabd98aa5eaf1a6b06ead89657079ccee030e3f4bc1c003656cda6ab3da8ce70b79c8dd6db595eab60b419afe,
  0x66b95b2d870371b4ce6933dc8e16f2a97abc57b315ac96434160db5d12c06093a25d404052908ec990916000dd6db91c2de6d355a8cd5833d9c4422a989600613656edd6db909657,
  0x1d8c4b63600389aed668b5152e15b37d6ed566b95b2d870371b4ce6933dc8dd6daa97abc57b315ac96434160de5d42cd44b53960d205059d530a12029482764c85016005b3756ed4,
  0x67b05a8ce55aa564e470b79b6c26b2c15ecc68335ff005220d4059210994426003856c5261b6596ad64b1da6b06d355a8cd57b3d94dd62ab188a95aacd9cae859a46c05168c128a4,
  0x5189800d970b15aaac54acd9ecd180c8be26002e178c155b1954bd5cb4d60dd5b395b0d970371b4ce57b49aaac54acd9ecd70b16161c3782ce6363100c4c4018294be3205801b4d5,
  0x67b39c8e16f2a97abc57b315ac96434160db5d10c12a83a25c8a764c84812005b2e178c155b81b4cf5631954bd5cb4dcad96c3756edc582bd98d267070de033102c80a5131cc8609,
  0x5c2f182ab6ead9b4d457b39c8de632a97ab962b116ad5562a566cf66b8594d92930d5ccb56b258ed35802c386f3100c4ca421024e6322e17c782d4a02400e56cb61bab770371b4d2,
  0x57b315ac96434160de5d070de0934814164113030cc754c110ec990a02400af5c2f182ab5631954bd5cb4d60090e1bce63613001c0dc69369aad466abd9ece72b65b0a5521001600,
  0x64b1da6b06d355a8cd56339cad96c149c2c3702bd5ac86933c120739838386f3581416312d98476351a2511e3817a6c180069ae182ab6d355a8cd54b396ce15bb3dc8dd6daa97abc,
  0x6a355bce17236dba1a0d9f0fa19048019ace60aad5ed45b375b2d35c2f1541c37825fafe00c0205048283007078420e1201002e178c155ae57aaa632d988b56e2a566dd653155ccb,
  0x70b599ad96c2a562e357aa978d2683956c010483c060b21014184f0c944f20601801cad96c38da0e0552a562d267b91c2de00bcc1c1928940360c00361b2e567b4954ce6d371c0cd,
  0x68334020979c2c9e0500391c2de72b65b0d6552a562d06680412032b8400a197993c06006f385b6dd722a562e357aa978d2683956c032b81416410800412513c8180a006db75c8de,
  0x5580554b954acd62d3563917c492687c0600292e9b2d8663255ac860afda6af5c2c956a958b9184e55bb8d60aa5eb49a0010480c0a110ca69020785920a229069ec02006b2a952b1,
  0x6ab519aab67b38904c018440a652b3f5f416158b1f6867e00c00525d2b58eb469805b2bb6b2b952b568334226502858d0050031d6aae55afd52b45934d5ae460194ac230280170b2,
  0x592c556c1552f170ce57b6d6c861127c2e47360080c006eb6dc8e16f369aad466aad9ece158b10c05002e154b959ac5a0ac5d31d6aae00afd52b45934d5a526caedbadb72385bcda,
  0x55b0578b8682bdcadd6035158c466ab9c2bb70371b4ce553499e037384432652b059d2eb7e3b1de05381b8480610a2d3ef20c1f5e0f103001aad466b8580e06e3695cd267b7576a9,
  0x6d35156ce603857cd5572b188cf6693492e97e01d0c220f2300e0055ac970d358acd52b95500580dd5f3515cac623399a4d248843a8b0380174d863ad402bf54ad164d356b64a4e3,
  0xea38b6891a8211e721b81c00ab592e16201602f952b559ab996c467b796ee1612b18cb9682bd98aa5eaf1a6b0723149a4911078b88a050a0e4771983000b25c34d62b354ae55401,
  0x5fb3d5ede5b134921e17950fe0402000a4b25c34d620155b01babe6e34952b559ab996c472b65b0db5bb69aad466b3d9cac632a97ab9682c1c8e16f0189a4901b9c0e201e8310c21,
  0x5caa802c75ab4d5cd929369aad466ab19ebe6eb0d52b4592b590ab60afd9caf6dad80c4d2480c0e65168111e1d1714cfc020380170ac69ac566b9550057ce161aa568b256b2156c1,
  0x32d8cb05631152b559b355c5273ba5105a7dbe80e0057b4170bc5530556d358ac95201031240e6e0281800d86cb959ed255b39b4dc70379c2e46db74562c02a1c5405002e162b3,
  0x67b7586a95a2c95ac855b057ece57b6d6c4d029b81c1e061945a8f1714cfc0206001aad466b81b8da672ada4cf72b65b086438a81c00292e9b2bb00ab58ea95aad1a6ae08858ca0d,
  0x583918a0537134181d02194425b448204e723b8cc180069ac566a95caa802d92930db4d56a33558cf671345a044781000d05c2f162b35caa9c2be00b1d6ad357364a4da6ab519aac,
  0x6835802aa5c2a564b169aac06f3279241806002ada6b1592a570aa0080c0c07069241803002e182ab58af802ad63ad180a95aacd5ccb62339b6b76eb0958c65cb415ecc552f578d3,
  0x6130554bc5c2bd98c96434d60e56cb60a4e355afda0dd6db91c2de70371b4ce56b499e03799288cf47abd9eef8028a84a6e03a6870821c8e93a0b00379c2e46db7482420581c00cd,
  0xb8174aa6eaedb8d254ad568db5bb95b2d865ab592c7682c1b4d56a3355ccf67391c2de01bcc940b2b0b4ba380313d3a151d1f02e914a98c103d49a787e0c002c958cd58acd52b9,
  0x662a97abc703496ee56cb6196ad64b1da0b06d355a8cd5733d9ce46eb6c06f32502cac2d2e8e00c4f098e49c7c010602a744b0207a934f0f810006b2c97eab6194962b969acd88ac,
  0x553395ecc6434176e15d32d92b056b1d52b55a33d5cde5b80de64a2781816561697418131c820f8990c05524640500c00d6592d17eab6194972d359ad588ac00aa562b65db8574af,
  0x4375b6e41c8b8aa8002010000902814000655b4d62b254ae154012482400065634d62b354ae554012682000030481800b96b2c556bf59364a4c300ab188b369b91badb6d355a8cd,
  0x395b0d929381b8d272379c2c302b41b4d56a33558cf6e82410be54ad164ad642ad82bf672bdb6b61c0b4089d1d0bcaa8047874a67e01010000657b417ec155b215a05592d152c3,
  0x1e82800c0042f95ccb5631988ce6e8258406662f5a6b0708059405682a978b856b2156c15fb3d5ede01ae8440e1087512273b81c7880369fc2804000115cd35a2d552c756804ca01,
  0x3b8100004610241ae114010000f5833d88c65632d5c0445010000d5f02410e10f03c000c048381a0005b0002096e884180002028160000b61b2e56733d5ccd6a355b4d26e3813e9e,
  0x54ad164ad642ad82bf672bdb6b640154a67e01008000457b3970bc55305560c3601000046500416dd1d810000d57b417ec155b215a054003400040383400045834d78bd553315e06,
  0xaf810050707844284501400016037412c25732d5ac963b39602113a440a0002b2156c15fb400caf662a97abc6980580dd04b095ccb56b258ece582000e77010844e9101001a005,
  0x5d0080a770388414221e1b4fe140080160d35e2f554cc032b590ab60afd5ebe7082580016537410c56d2b958c467b380a77071f83c221d8c51a07002c19ec4632b196ae61025c2c0,
  0x6811740300b6c24010001998bd69ac1ba096038402ca552f170ad642ad82bf67abdbc03
]
private def cert0 : Certificate := ⟨9, 9, 511, 63, 103, 71, [0x8540429820b41054082884140209a104b, 0x90d04850241a10b50857842b4215810ab, 0xa2f8516c28ac13e709f204f8c27c013de, 0xc0f85cac2e5017240b8f85a382d101681, 0xc76063a031ca18e30c17060ac30501824, 0xddc06b8035b81ad70d2b86944349418ef, 0x10110761c3b021d7a0de386f1037821bbd, 0x120c8897c44b22252104c88254405e2029, 0x17cb0be505f26259212c609614484c2420, 0x181e8c0c860602fab17d40be985f4a2f99, 0x186e0c36c60ce306418318c18860c23040, 0x18bb0c5d462e8311018860c42c621430dd, 0x193b0c7f863fa319818ca0c64c6324317d, 0x1aaf8d3e869ee34f61a7a8d29c693e3496, 0x1ba88dc286e0e37061b828d6846b3c359c, 0x1cf08e78073be391b1c850def06f583761, 0x1eca0f39079a63b1c1d8d8ec68749239e4, 0x200a1000c7bd43de71ef10f7847b2c3d95, 0x205390298812c40922021100fc807c403d, 0x22a2113b089b642bc2155903fc815640a8, 0x240f9205c901c46b32351115348a8c4545, 0x69be34deda6f4d37969bc34ddda6ecd375, 0x69c234e0da704d38169c034dfda6fcd37d, 0x69c634e2da714d38969c434e1da70cd385, 0x69ca34e4da724d39169c834e3da71cd38d, 0x69f9b4fc9a7e2d3f069cc34e5da72cd395, 0x6a083503da81cd40d6a0634fd9a7ead3f4, 0x6a0cb5061a82ed4166a0ab504da824d411, 0x9eedcf76a7bb2d4206a0eb5071a836d41a, 0x9ef2cf7927bc73de19ef04f77a7bbb3ddc, 0x9f03cf8167c053e009efecf7ee7bd13de6, 0x9f434fa167d093e839f33cf9967cc53e3f, 0x9f484fa3e7d1d3e8d9f45cfa2a7d113e87, 0x13e92], c_0_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close0 : Refutes (483585, 1557936, []) :=
  check_sound (c := cert0) (by decide +kernel)
private def c_1_0 : List Nat := [
  0x36b1e900b6dfd0cfbec5bde2e60138921000d0cfdfd5d4d1cccb0e107e0e00dcd9d6e8121200e7ebe800e7d2d1eae700e7d1d2e9e700e7cdcce8e700cccde7e7,
  0xceb8dfd0d7c4bebdc5bbb6dac9dbddd4d3cfc0c7d2cdcccbdcd6bfc3bcd9d5c6d1ca6155223c750e107e0f5f21636f6a382a92a6780447aa5013a89d9c1b8937,
  0x59840e027e05eb176e0894953ae900dbcdb8dfd0cf716e386e00d2cdd1cccbdcd9d69d9c1beb00b6d002e20200d0cfdfd5d4d1cccb4a4caeea00c2d8deb7c1b9,
  0xd1cccb5d2f31a3ee00d1cccbdcb6d2d0cfdfd5d4dbbd0e027e6e0508eb94173a956e00c5b8d6d9c1b9b7bec2bcd1cccbd0cfdcb6d2dbbddfd5d461553c22e9ea,
  0xcbcdd2d4d5dfcfd0c5db8438a64a4caf8400d2cdcbd0cfdfd5d4dbc560ad4a3aa68400b9c5b8e6606000d6dcbec2bcd9c13c0e6e8422ee6e00d8b7d0cfdfd5d4,
  0x4a4caf4c00b8d8b7cfc1120e70f0f15d1cf200ccb7e35af100ccb8e66df000d8b8120e6eac70ef00d0cfdfd5d4d1cccb383aacac00dcd9d63c12e96e4e846e00,
  0xb9c2b7bec5bd120e585e4c938d00b7dcb6dbbcd0cfdfd5d4d2cdcb5e088d17199d5e00ddd4d3dad7d6d2be4b4d98f300d6d9dcea4c4e4c00d0cfdfd5d4d2cdcb,
  0xddc1d7c4bbc7b8120e70f2f068e0581ce35c252a6ae000b8d8bebdd1cccbd5dcb6dec5b9c2b7ddc1dad7d6120e70f261ef4c93027ee00508f3a75725328de000,
  0xd0dfb9dbbedcb612027e05eb170e769a08f600dcd9dad7d6dec24e4da1f500d0cfdfd5d4d2cdcb2f31a43100dad7d6ddd4d3d2cdcb3230a4f400d8b9c2cfceb7,
  0x120e70f2f061581ce37ef45b33f576f68e8903070d0b9b0300c5c1b8d8cfb9cdb7bec2debcdab6f2120e5870f01cf4e3e061315bf5f6818e075b00cbccd1d5cf,
  0xf340af08b07c410300cfdeddd3c5bdbec2bcd4c14c1cf4a14b8f7f1e5b00dcd9d633315e0b00c5b8d8c2b7cfc1d1cccbd9d6dbb9dec3bcd3dab6dcd5bad2bfe0,
  0xb9c7d8b8bec5bdd1ccd5dfd0bfc3bcc4dad6c6dec2d7d4d3ddc8d2cdcbdcb6cecadbbbcfc9ef120e6168f0f270034c93020b7e05eb175b8d88293234a1f5454b,
  0x4b5100b8c5d7dab9d5b6ddd4d3d1bedcd9d6d2cdcbdbbddfd0cf613b74510539971b9d95175100d1b9bec5bdd5b6748f055100d0cfdfd5d4d1cccb4f51b53400,
  0xd6bec5bdc2d4d3ddccbbdec7cfc9d2cdcb120e7b34585d8d4c323393a1024b4978ab4151aff55b00c1b7d7b8bec5bdd8b9dec2ddd4d355612165930e750b51a1,
  0x880b29203269a108409594a2350d9b3500bbc4c2ccb7cfc9b8d8b9dcd9dad7d6dec5ddc15b120e7b027826535a410b6475f64e4df5a7255b00b9d8b7dad7dcd9,
  0x7f1e6b49eb175b0395f33b97ab141400cbccd1d5c5becfd0dfd8b7bcc4c1dad7d6bbc7b8c2b6ddc8dbbddec3d4c6dcbad2bfef4c9312027e05eb175b030e5d8d,
  0xcbccd5b6dcd9b9c2b7d1bedad7d612027e05081b56974d1b00cfd0dfbcc2c1d3cbccb6c5d5d4b8bbc9dddbbddad7d6d1bedec7d9c0120eef4c93027e054b8f35,
  0xbb35ef4c9312027e055b030e4b8f7f1e6b4914081b71203bf1ab2652791400cbccd1d5cfd0dfc4d6c1bbc7b8dbbddcb612027e05eb17ef5b0329206995082000,
  0xcbccd1d5d8ddd4d3d6c9d2bdb9c5b8dcb612027e050e647539449462081b00120eee0b0b00cbccd1d5d3c5bdbec2bcd4c1ddc9b6dbb8dad7dec7cfc4dcd9d6cd,
  0xcccbd5dfd0cfc5dad7d6bbc7b8dec2dcb6ddc1dbbd03ef124c93025b7e05eb173514a73b0b1b69a10825950200d6c9bebdb9c5b8dcb6121b4c51449162081b00,
  0xb8e66f1400bec2bfc3bcd5c87f853d0b00b7c2b9dcd9d6120e0258ee33310800b8d8b7c2b9dcd9dad7d6dec5ddc1120e02587564eff60b4e4df5a7250500bed1,
  0x91ad1ce35a5c078e31331e00d8dcb7c2b8c5b9bdded9c8ddd4d3dbbeb6dad7d6bfc3bccfc1ef05120e02645825963075934e763f0b189a071a14861cf41b00ce,
  0xb8bdc5bed8d6d9dcb7c2b9cfc112030e025875ef05934e647608891b1e20141c0300ceb7e35c2000d7ddd4d3bec5bdd2cdcbcfc1ccceb7dab6debcdcd9d63b39,
  0x3864100500dad7d6e811030012020200c8d5bed2bfd3d4dddbb6dabcdebadcc3b9d6d9bdc5d80eef027505934e7608890d1b8e03079a189b983d0200bcc3bfdb,
  0xf1ee1d0fe67e0d00dcd9d6844e0800d4d3ddb6d1cccbdfd0cf02b9c5b8bec2bc030f097ee3052f65834c0700d0c1b9c2b7e3e61d59054c0500cfd0dfb9c5b8e6,
  0xd756c467b341000dcd9d6c2b702b9c5b80307ee3331580d4c650700d8b8030dac700d00d6d7da0de8110d00d6dcb9c2b7d9d0c1ddd4d3d1cccb6e3ce9085922,
  0xbec5bddcd9d605e91d4d6d913c090002b9b7d4d3ddb6d1cccbbec2bc0307594c100f097e83110700b6cfc1bec5bde2e3e6011c921100b902c7b8d9c9d8bb4c03,
  0xd6dcdbd5c9ddd4d3d2c7683b344e480eaa4339a80e00d8cbd1b9c9ddd4d3ccbbdeb7b6dfd0cfbec2bcea750eae74420f785fe2e3012f830e0002d0c1dad7ccb8,
  0xb9bec2bcddd4d3d1cccbcfb6654c830e0f7ee2010e00b9bbb8deb7dad7d6dbc2ddd4d3dcc4c7d2c5d5c968654c6c725f3b0ea6a0392da8a5430e00b8bbd7dad9,
  0xcfd0df02c5b8b9c2b75f202f5709654c0e580900b702dedcd9d6d0c15f200ee9083c1df00e00decfd0dfbbc7b802c9d9c4b9c2b75f202f6c0e462b550e00b8c5,
  0xb54227e3531e00bcd6d9dcc9d5c4ccd1d2cdcbdfd0cfd8beb9c2b7d4b680334328ae97a4544a2f9958041e0012181b00d6b6e8ed061800e8121200e7ec1200de,
  0xc4bfc3bca032239f86a5913f43a8162d892d00dbc5d8c7dad7d6a6a93b2900c7bbb9b8debec5bd72656c901e1e00bebcd7c1ded1cccbc9d0c4b9c2b780215f1e,
  0xb66c6572341e4e292d5f202f275883a0b53343288b54041e00ddc12d252d00c2dac1ddd4d3dbc5a02d2339a62d00dbd7d6dac1d8c2bec5bdd9c8d5c9d2c7c0dc,
  0x9c19893736b13300b9b8dbc5ddd4d3dfd0cfd2cdcb631438a64b4aaf2d00d9d7c1deb722215f2900bbc7c5b8dedfcfd0bedbcccbdcd9d6c9d5c4d1bcb9c2b7d4,
  0xd9d8bedeb7c1b9c5bbc7d7c4dfd0cfceb880ea22995f21636a2a3338e66f3300d6dcc5dac9dbddd3d2c7cfc0cccbdfd4bfc3bcd9d5c6d1ca3ca647aa50b5a813,
  0x773500d8c7aca92d00dcd9bec2bcdeb9dad7d6dbc5d0cfdfd5d4d2cdcb3c298008774da6383aad2900dcd9c1c2b7b9c5b8dad7d63c222959632d334d2900c2bc,
  0xc5be1e29ac902d92347d50b5139c1935314e26a0245f89323f861300ddcfc42e26202600b7deb9dcc1dad7d6dbc25977244da0313100dbc5dad7d6deb9a6084d,
  0x80222e00c7b8debb02d7c94c131e6c7d26451e00bdc5be33902600c9d9c4d8c24c462b9f1e00bcc3bfc8d9d6d7dab7dec1dcc2dbd4d5dfcbccd1c0cfd3ddbbbd,
  0x152445412d3cadaa3a070002d7c9bec5bd132945902400b7decfd0df02b9b8dad7d6c2bcbec5bddcc15f202f57091b1e652e4d8191240900c5bdbec2bcd9c190,
  0x782874140b31500b8c5b7c2b9025965e92e1b0900c2b7b9c5c1b8d0c4de02bbdac0d7cfc9dcd9d6d2cdcbdbc7dfd5d40757205f2f091a1e65051d2e6660277d,
  0xf1500c3bfbcbec1c7b8c4b7c2b9d0bbdedad6c8d7c902dbc5d2cdcbdfd5d4592065051d66277d600782874d3e451531a6ad3a1500c3bfbcc2becfc9ddc8d8ca,
  0x700b7c2b9cfd0df02debcbe82154c10205f2f1e581b0e0e00ddd4d3d1cccbcfb6bec2bc4c03100f7ee21101831000b9c5b802d1cccbddd4d365050915030d7e,
  0xdad7d6d0c4dbbec5bdcdcbddd4d3c9d2c7dcc0bfc3bcd9d5c8d1ca6c347b68654c7e780f427273533b4e27a691af3943a816893f3db10e00cfb6e2010100070e,
  0xbfc3bcddc8226e3cf1ee1d2fe666ad7e273a1f7da6494baa7f9e042c8887401500bbc7de02d9c9c2b7b9c5b8d707c16c720e465561210e00d8bbdeb8ccb9c2b7,
  0x6345120006e912180600d9dcdec2b7bebdb9c5b8dad7d6b66e3c0877594d91621a15060600d6dcd9cfb8cdd1cccbd0dfd5c1debbc5c9d3dbc7bed2c2d4b6dac4,
  0x8917eb0100bebcdcd6dbc2d9da07c1de02bbb9c5b8d7c94c83010ee9124e0813a046237d63450100dcd9d6dbc2da07c1bbc7b9c5b8d7c94ce9064e0868a0236a,
  0xc5b8b9c2b7cfc14c01e16458e3e61c0100ddd3d1cccbdcd6c7b8bec5bdd9c9d4b6de02bbd707c4bfc3bcdfd0cf4c0111307e0ee9083cac689246047d0b2af12f,
  0xd1d0cfdfd5d4d9c8bfc3bc4c0e9230011b13467d2aa38b862f193f890e00dd07c1de02b8dfd0cf257214380e00c107d7b802debcc2bebdc526908072210b0002,
  0x48c0400b9ddc9debb4c7734497d0700dcd6d9dbc2c7de02bbd7c9da07c1b9c5b84c011b130b4e460ea06c7d084523630100d3ddbdc5bec9de02bbd707c4cccb,
  0xa38ae80ce51f28b4b238670a6b0400ded7daddd302dcd6d9d2c5d5c1bbc7b8cccbd1b9c2b7dfd0cfd4b6d8bc0177094d5965134b072d3c22a53a1f6ba38b542f,
  0x655909041b0668f0451d7df12b0400c2c5b9d7c9de02cedcd9b7bfc3d1cbccbcd6c1d5c4dbd2cadfd0cfd4babbc7b801650509597704457d7a2b52274f5a86e4,
  0x60201d3d4dd0f01000203cbccd17e020001030300040205020004010d060004b8c5b9026504000110040001040100c4d9bb02dec1d0c9d7b8c7b7c2b9c577
]
private def cert1 : Certificate := ⟨8, 8, 255, 63, 150, 72, [0x12ec097584ba425d112e80973c4b9825cb, 0x135689aac4d46267c133b099d44ce825d9, 0x13c389dfc4eda276b13b509d804d6026ae, 0x13db89ed84f6a27b113d809e304f142789, 0x14058a018500a27be13de89eec4f7427b8, 0x14160a0905026281214080a03c501a280c, 0x144e0a1c850dc286d14340a0c4505e282e, 0x14650a318518828c214548a29c514c28a4, 0x146f0a37051b628d9146c0a35c51a428d1, 0x14a98a52c51fa28fb147d0a3e051e028df, 0x67ef33f759fb8cfdb67ed33f6452b02955, 0x6803340099ffecffc67f933fc59fe0cfdf, 0x680bb4059a02ad00c6805b4029a012d008, 0x6814b407da03cd01d680db4069a032d018, 0x68393414da0a0d04d682334105a05ed02c, 0x685bb42d9a10cd0846840b41f9a0e8d073, 0x686134305a17ed0be685db42e9a172d0b8, 0x68723438da1bcd0db686c34345a198d0c3, 0x6891b4489a216d108687fb43a1a1ced0e5, 0x68e8b4739a390d16368b1344fda258d129, 0x6938b4931a492d24069043481da3e0d1d4, 0x697cb4b51a5a6d280693fb49f5a4f4d277, 0x69fcb4fe1a7eed32e698334c0da5fad2fc, 0x6a00b5001a7fed3fe69feb4ff1a7f6d3fa, 0x6a04b5021a80ed4066a02b5011a806d402, 0x6a08b5041a81ed40e6a06b5031a816d40a, 0x6a0cb5061a82ed4166a0ab5051a826d412, 0x9bd2b5081a83ed41e6a0eb5071a836d41a, 0x9f704fb767d733e9a9f4ccfa5e7ceb37a8, 0x13eea9f744fb9e7dcd3ee3], c_1_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close1 : Refutes (746529, 1560480, []) :=
  check_sound (c := cert1) (by decide +kernel)
private def c_2_0 : List Nat := [
  0xc29fad9ea7a6c6a0cfaf0e0d515d2e0c8653143000c8c9ce2f0e0f00d0cfcecccbcdcac7c2a0c6c33130870e00c3c69ec2c7cacdcecfd0cbccc8c90d0e0f6a0d,
  0xaba4c1b1c5c9accdcac7c3afa2bebcc2cecccb9fb2aec6c8b0a3c0a1bbb9c4a5cfb80d0e5d51105b81027b0830989d148e4d761689360e00a9c4b7d0accaa2b4,
  0xaec1b2c5a5bad0b3a0b69fb1adc6a40d0e2f5d5110143661168e6408757b39226f3100c3c6a2c2c7cacdcbcccec8c9cfd03f3d3e9a3000ada69ea9a7bda0b6b4,
  0x2f5d511031222a982e0c5f3100a1bbaec19fb2b1c5a5bad0b3a2bda0b6b4c6a4757b3922852200a6cea7b4afcfb8b9a8c4c8b0c0bea2bc9eaaa9c2a3c9aca1bb,
  0xcccbd0cfcecdcac7c2a1c6c33b3c8d3b00c9caa5bec2b7d0aca0b49ea9a7c6a22a982e0c5f3d00a6ad9fafcec4c8c9caa5bec2b7d0aca0b49ea9a7c6a20d0e,
  0x3010313c1476580c757b912006246f8c280e00c8a7a9b4a0bb9fb2aec0bec5a5b3c9b5caa2bcc6c2a1b99eaaa8c4a3d0cfce0d2f5d303d759120243b9361483c,
  0x7e2f00a0c4a6a79ead9fcec9c80d0f510e1c0e00ceb4a9a7c4c8cfaf9ea8a6acbbaec1b2c0a2bebcc5a5b3abc9a0b69fb1ada4caa3a1b9c6c2d0b50d0e2f5d51,
  0xc6a5c8b8cfb0a1b99eaaa8c4a35d51149892321a613100c4b6aba6a79ea0adcdc7c3cecccba4c1b1c5c9acd0b7caa59fb2c6c20e4f6b020d0f5170801d7b082e,
  0xa6b6b1adaba4c1bebdc5cfafc9a1bb9fb2aec2a5b7d0aca0b49ea9a7c6a20e0d0f5d30514f6b022f96140872312e0c5f2f00afa6ad9fa7a9b4a0cac2c0a2bebc,
  0x247522208c3b48612200c9b7d0aca0b49ea9a7c6a22f0e0f0d2a312e0c5f3c00aebba1caa59fb2c6c2727e313100d0cfcecccbcdcac7c29fc6c31e1d801d00c4,
  0xc6c20d0f5d5122140e1d2f30967520547702397d2000a9b4a0a6a7adc0a2bebcb5bb9fb2aec5a5c9b3cac6c2d0cfcea1b99eaaa8c4a30d0f510e1d2f5d303c91,
  0xb4a9a2c4cfafc9b7d0ac9fad9ea7a6c6a00d0f5d510e2f2214202a312e0c530e00afadc4a7a9b4a0cfc1a2bebdbbb2c5a5b39ea8a6a1aec9abd0bacaa49fb1,
  0xcfced0afc19fb2b1c4a5a2bda0b6b4c5a41e157a84222f00c3c6a4c2c7cacdcecfd0c8c9cbcc4a494b9c2200c3c6a5c2c7cacdcecfd0cbccc8c94c4d4e9d20,
  0xc8b351561f3d00bbb2a59fae9ea8a6c2a1c9ac7254083c00c0bea5a2bc9eaaa9c6a3d0ac92680c3100afcfa5c4b1b29fc1a4bdbea2c5adb6a02f6e22957a142f,
  0xc3a4ccab0d3d1f61231a9b1825506c041f00ca9ea6c6abc9aca4c19fb2b1c2a53e590208783f00acd0aba4c19fb2b1c6a50c067c3e00ada7a09fae9ea8a6c4a1,
  0xa2c6afcbb89ea8a6a1bb9fb2aec3a5ccac0e0d3c3d1d6e3f1f5d14311a61329a123455730a3200b3a1b9aaa8c4c8cfcdcac7c2a3c6b0cbb59ea7a6a0b69fb1ad,
  0x3c00bca9b9aac4a3cfc8cdcac7c2a2c6afcbb89ea8a6a1bb9fb2aec3a5ccac0d666114109a123455730a3400b6b1adc5a4a0b4a9a7cfb0b9aac4a3c8cdcac7c2,
  0xc6a0b69fb1adc3a4ccab53279b18255a6c040400cea4c5adb19fb6c8b0cfafa0b4a9a7c4a29eaaa8a3c0a1bbb9c2a5c9ac0e321c6e0d34161a31145d1f608808,
  0x580466611036690802940400cea4c5adb19fb6b0a0b4a7c4c8afc0bea5a2bc9eaaa9c2a3c9ac0e1c6e3e0d16045d108e64080400a7cfcac7c2a3b0cbb5cd9ea6,
  0xa0b69fb1adc2a4c9ab200e2f31227a041a344f6b023400cea0b6b1adc59faea6bca1b9aaa8c4a3c8afcfb8ca9ea9c6acc9aba4c1a2bebdc2a5320e0d1c6e3c3e,
  0xa7a09fae9ea8a6c6a1cfb35358212f00c6b1bdb6b4c5a4d0ce9fada7a6a0a2bc9eaaa9c4a3cfb5200e0d2f315f346e841e305166271e00c1b2c4a5cfb09ea7a6,
  0x2100a7a6a8d0aca1bbb2aec69fb1ada0b6b4c5cfbaafa4c1bd9eaaa9c4cec9c8b5a3c0a2bebcc2a50d045651320e2f0c3e7c766e8438301195664c238e2f00ad,
  0xc69fb1adc5c1bec4a5c8af9ea9a7a2bda0b6b4c2a4c9ab200e0d1e2f5853211d6e223f95105b81021e00c8c9ce1c1d1d00ada7a09fae9ea8a6c4a1cfb3515621,
  0x1c1c00bec1b2c4a5d0cdcac79ec6c3c9aba2bdb4a0b69fb1adc2a4c8af2022957a0421066a02816b1021009fb2b1a4c1a2bebdc6a5cfaf7c97142100aea8a1a6,
  0x7c97150a00adb1a9aa9ebcc3c7cdacccc5b4b6a0bdbea2c1a4bfa3c0b9d0afcfbacac6c2a1bb9fb2aec4a5cec9c8200e9d0a218430950d666e44318b15387e74,
  0xc0bea5a2bc9eaaa9c2a3c9ac0d0451320e6e84301166238e640804001e343e1c00cdcac7c2c3ccacada0b6b4c59fb2b1a4c1a2bebdc6a5d0af0e9d0a216e841c,
  0xd0cbcc4748469b0a00c8c9ce3a3b0800d0acb1bdb6c5a49fada6a0b49ea9a7c2a2c9af0e1e0c0a081c6e84044f5b110400a6a79fb1adbda0b6b4c5a4afc4c8b5,
  0xc4b0ccbfc1b2a5a0b69fb1adc3a4cbb71d227a1943796c2b1c00c4b0c9bfa0b6ada4c19fb2b1c2a5c8b71d227a17416b78290c00c3c6a3c2c7cacdc8c9cecf,
  0x9eaaa9a2bda0b6b4c5a4c19fb2b1c4a5cdcac7c2a3c6c3b0d0bf040e0d1d5156088a0a663084227a0c1c9b1b1e450c00c1b2a5a0b69fb1adc6a4cfb77c6f2d1e,
  0x1e00aeb2bba8aab9a1a5c5bcbec0a3a2c4a9b4b5cfb09ea7a6a0b69fb1adc6a4d0ab0d040c7508610a91305d560e6e271a536f061c00ada7aea8a6c0a1bbb9bc,
  0xa8c6a31c040c750e6e0639630600a7a9b4b2bbaab9bcc0a3a5c4bdbea2c1a4c5adb1b6a0abd0ba9fae9ea8a6c6a10e0c6e22040d7508610a9130955d1e063958,
  0xa8aa9eb9a1c4c1c5adb19fa3c0bebca5a2bda0b6b4c6a4cfb7061c0e0c6e22040d7508610a9130955d92852d0600a4adb1b6a0a5c5aeb29fbbabd0baa1b99eaa,
  0x9b8c251f870200aeb2bba8aab9a1a5c5bcbec0a3a2c4a9b4b5c8b09ea7a6a0b69fb1adc2a4c9ab0d040c7508610a91305d560e6e23164f6b020200a7a9aeb2bb,
  0x680b0400b6b1ad9fb2aeaaa8bcc5b49ea9a7a4c1a2bebdc4d0b8c0bba5cfb7a3a1b9cbb5cdcac7c2a0c6c30d0e040c6e752208610a91305d951c1e06378b2d02,
  0xa9a3c0a2bebcc3a5cbac658f090d00cda5b2c6accbb79fad9ea7a6c3a0067f092b500c00b7cfac9fad9ea7a6c6a02d0b530600c0bea5a2bc9eaaa9c6a3cfac92,
  0x1c2d0b5f53151e00a2bebca3c0a1bbb9c6a5d0b8928b371c00a6ad9fc5a7b4a0029eaaa9a3c0a2bebcc4a5d0afccb00f5e30520a669004150c13190d0e009eaa,
  0xc8ab24174f6b011e00ada7a6a002b99eaaa8c5a3a1bb9fb2aec4a50f521d0e62081e740e00c502aea8c4a1b7cfacb4a9a29fad9ea7a6c6a0d0af0f521d5e0856,
  0xc0bebcc4a5a2bdb4c5cdcac7c2a3c6b0ccb59ea7a6a0b69fb1adc3a4cbab0e1d516d742208620a9030841e9b1926506c030300b5c9b09ea7a6a0b69fb1adc2a4,
  0xa0b6ada4c19fb2b1c2a5c9b70e0357520874890a673083227b189b40166b782a0300b0cbbfa0b6ada4c19fb2b1c3a5ccb718426c792c1800bbb2ae02a1b9aaa8,
  0x7b22836d3091109b26436c82121000b5c9bf9fb1ada2bda0b6b4c2a4c8af24416b81101000a8a7a6aec0a1bbb902bc9eaaa9a2bdb4c4c5cdcac7a3c6c3bfc8b0,
  0xb8cfac9fae9ea8a6c6a1030e101d5104206d2296151c370b581200029ea7a6c1b2c4c0bebcc5a5cdcac7c2a3c6b5ccbf9fb1ada2bda0b6b4c3a4cbaf03200e52,
  0xbea2c1a4a0c4a6a7add0c5a8aa9eb9a102a3c9b0ccafcdcac7c29fc6c31262030e101d5104206d2296159b0d1713801600b1b6a5c5bdbea2c1a4afa0c4a7add0,
  0xa6a0b6b1adc4a4c1bdd002a1b9a8c5cccdcac79fc6c3afc9b0c0bea5a2bc9eaaa9c2a3c8ac0e0320101d516d04229615126216198011178e64070300b1b6a5bd,
  0xa9c2a3c8ac3011908e64070e00aea8029ea7a6b5a3c0a1bbb9c1b2c5a5d003bfc49fb1ada2bda0b6b4c6a4cfaf0a5752080f2889207b2245836d6f85140400a7,
  0xa6a0b69fb1adc6a4cfab1b1d0f286d536f051200cac7c2c9b002b49ea9a7c5a2d003ccb5cda09fadc6c31b0a1980170e5e2826711000c9afc4c0bea5a2bc9eaa,
  0x9ea9a7c5a20a041d0d6651300f5e0400d00302a0b49ea9a7c5a3c0a2bebcc4a5ccafcdcac7c29fc6c3c9b00a1b10125e30900d1380170e0d00b0d003b5c49ea7,
  0x9fb2b1c6a5d0b7520f83227b2090741a446f7c2e03000408080004a3c5a8aa9eb9a1026204000a300d0004a3c5a9aa9ebca202670a00bcaaa39fada6c402a0b4,
  0xaeb29fbba108740800031d0e0008aea8a10db4a9c4a2029fad9ea7a6c5a0565d1d0f520200029ea7a6bdb4c50da3c0a2bebc08a1bbaec4b0cf03bfa0b6ada4c1,
  0x370f11690107940100ca9ea6c6abc80802aca4c19fb2b1c2a5590107780f0003afcc0a04b813350e0e00ac0208cba5c3aeb29fbba1a6a89e5573090e000ea5c4,
  0x9fbba1af03cc0c0613763799092b5c0500a5c6b1b29fc1a4ac0802cfab01050b7c01009faea8a6a1d004b8c9030aafca9ea9c6abc80802aca4c1a2bebdc2a558,
  0x1b80a04c93304000ec3c6a2c201c7cacd9a010001af030ad01501000da2bda0b6b4c4a40183050100a2c3a7a99eb4a0b708cbac02c6bea5cdb8040ad0aeb2,
  0x301ac0208c807010004a1c2a6a89eae9f0154010004a5c2aeb29fbba10172030001af0a03c91101
]
private def cert2 : Certificate := ⟨8, 8, 255, 63, 110, 65, [0x854842a020b01056082904144209c104d, 0x9f004878243012120859842c4215a10ac, 0xa2e0516428b013eb09f484f9427c813e1, 0xb9105c842d24168c0b430518c28c2145d, 0xc16060a8304c18250c11060842e58172a, 0xd2a8693c31e018ee0c75063a431cc18e5, 0xde186b9035c41ade0d6e86b6835b21a5b, 0x1049080cc405a20270ec5876143afe1bc5, 0x11318897444ae209d104d8825c412c2093, 0x17ca8be504b2c259012c5090a84848241e, 0x17d50bea45f502fa717d30be605f2e2f96, 0x18858c19860ca306418318c188607a3039, 0x18cb8c658632a319418c98c43c621c310d, 0x1aac0d3e469f034f71a7b0d3d4694e3205, 0x1b828d7c46b40359f1acf0d6746b38355c, 0x1c8d8dee46f6a375a1b848dc206e0e3706, 0x1eca8f390748439e31cf10e78473c039df, 0x201f900f8807a40141ef50f6647b303d97, 0x20ab102a8815240a820531024880824040, 0x69bbb4dd9a6ea481f2359913b08578415a, 0x69bfb4df9a6fad37c69bdb4de9a6f2d378, 0x69c3b4e19a70ad38469c1b4e09a702d380, 0x69c7b4e39a71ad38c69c5b4e29a712d388, 0x69cbb4e59a72ad39469c9b4e49a722d390, 0x6a09b5049a7ead3f469f9b4fc9a7e2d398, 0x6a0f35071a836d4196a0c3505da82ad414], c_2_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close2 : Refutes (746529, 1304496, []) :=
  check_sound (c := cert2) (by decide +kernel)
private def c_3_0 : List Nat := [
  0x77051e58215e282f00b5b694b4bbbcc0c6c7cbc3c4bebf3436378b2800bfbec0bcbbb492b6b5cbc7c6257828250096b3a4a397919f909998b992c39d6e4902d0,
  0x2e0155580a384e5e327d3b3e8c34009fa3cbc4acc39db0afad91a4a0b597b3ca9692a8bac29ea593ab9ab8c9a794ae909c9bb995656a6ed0412f40022588698d,
  0xc3ca9793adbab82e327f3600afb0b3c9a9a496a8ac9dca9299b8c2b191a09a9894ae909c9bb9c4c3b293adabba97bfbecbc7c6c0bcbbb495b6b5882844246977,
  0x9a9894ae909c9bb995b293adabba974e5e36317d333600b5b695b4bbbcc0c3c4cbc6c7bebf3b3e3d8c3300bfbecbc7c6c0bcbbb493b6b53133803100c2accbc4,
  0x7d333700ada49791a0909a98b993c39e6a4e063600af96b3c39e91a4a0accaba93adabb8c4aac2b195b294b0aeb5978828348d3606692e7f7b2c3881340091a0,
  0xadc4a69d3403542837303b7d335e060981555b242a2e862a00acc4b193ab909c9aba95303a5a3b0091a4a0b5c39e94ae909c9bb995b293adabba97693606315e,
  0x1700b590999892a891a39fb996c39d652f4966022f0096b59fa391a8922f65252a2f0097b8afb094b396acc2aaa9c9ba9a9093ca9992b5aeb295c39eb99b9cab,
  0xa4a0b5919f9998af92a8a69694b0aebab2ad9793ab909c9ab995c39e652f176b6f30410369314a25742883337c59061a00c7c6cbbfbec0bcbbb491b6b51a1772,
  0xc4ac0354285e337d30312f00cba096b3a3a4acc49dca9198bab8c9c29e909c9ab995b293adabb597c3a219186b6f71300331510905597a140500b3a3accbc49d,
  0xa0909a98b9931a05494e252f320097baabad93b295b99b9c90ae94afb0b3962f88285e337d312f00c3c4cb323131009d92a69994ae909c9bb995b293adabba97,
  0xcb9da8b9c39e9f98a69b9299a1c9a9b294b0aeb5c4ca95909cbab1c2a296b391a4a3b8971a05320a02096e6606254a5455102481156238136d13009f999291,
  0x253788613435743200c4a1b391a4a3ba9794af92a8a6b99610286f74343700bfbecbc7c6c0bcbbb496b6b53f428e3400919f9892a6909b99ba94c4a14a541032,
  0xc9a996b391a4a3b997280f35888a7634246e3b00919f9892a6909b99b994c3a149530f3700b5cbc4b3b097ca909bbab8c9c3c294af92a8a6b99613731a0a0932,
  0x94b396b8ba9f9192caa4c2c3a393989a90a0a1c4aeb295abad9b9cb5a6a81a13733237253b5e337d8331104e6f1834716887241300a1c3c2afb0ca9492a6bab8,
  0x35613d0091a39f94af92a8a6ba96c4a1677510320091a4a396b394b0afb997c3a16e870f0f00b5b697b4bbbcc0c6c7cbc3c4bebf4345468f1a00a9c997b9afb0,
  0xa8a6b596cbb2b0ab9a94ae9c9b95c4a193ada4a0b997ca919098bab8c9c3c2131a65730f343225370a093d82335a5f31106a51183e00c9c3c2ca94909bbab828,
  0x892100b3afb2b0ae97cbc4c2c39da69b9994a39f9692a8a791a0909a98b9c9a5ca9593abbab83e131a878241400233532532677717214e311e7e1e00a39faf92,
  0xa3b3969d94ae9c9bc49ea4b5c3aac2ac95b2adabb99791a0909a98b893c9a2131a3e1e2835216e013d5d07692b2e7c4d163f00cbc4c9c3c2ca9694afbab84140,
  0xc4c9c3c23e131a1e2835210f3f0a093d1e00c2c3c997a3a4b3ca96afb8c49d94ae9b91a098ba93ab909c9ab995131a3e1e2835216e173f89035f4f3331593f00,
  0x191700aeca949bb891a098bac9c3c293ab909c9ab9955f614f330931594200c49eca96afbab2b0b5979dc2b194ae909c9bb8951e3e130307898101385d3f00cb,
  0x99b9942117193e41400275702511533f00b391a4a3b997cbc4c394af92a8a6ba963e131ad06e254175210096b391a4a3b9973e131a216e3f42171900c3c4cb17,
  0xb8c49ec2acc9aa94b0ae91a4a0b595b293adabb997c3a22119131a3f8711171e3e01514d072e2d81697c144300cbc4c2c39dafa8ca9691a3bab8c9a192a6909b,
  0x17316a1300b3b0af97a196a3c49d94ae9ba0ca9198bab8c9c3c293ab909c9ab9953e131a1921173f87114370035f4f51333109591900afb396a19dcaba909a98,
  0xa8bab8136ed040262777190097b9a0a491ad9395ba9a9c90ab969fa3a8929ec4b5aeb094b2999ba6b1c39dcbafb3131a3e1e192887824102333953812507675a,
  0x77320181551f0a5e1e009d92a6909b99b994cbc4c31a130253271e1e00cbc4c3c297b3ca9692a8bab8c9a941408d77241e00b391a4a3b997c9c2cbc4c3ca9692,
  0xb8c9c3c291a0909a98b993131e41036e661a262755094e2f1e0091a39fa9c996a8c29db2b0b597ca9299bab8a7cbc4c394ae909c9bb99513191a1e662226272a,
  0x95c49e17281e2136312482337d5a071e00a9c39e92a6909b99b99413220653240091a4a396b394b0afb597c4a16c851021009db3a497a8a39f96cbc4ca9299ba,
  0x2100a4a3a8a6a996b3afb5919f999892cbc4c9c3c2909c9bba95b294b0aeb9971e17136e348875232785490a095f3d3382210094b0aeb9b2ad9793ab909c9aba,
  0x909b99ba94cbc4c3211e171341036654272a00b2a89fa991a4a396b3b0afb59792a699bacbc4c394ae909c9bb9951e1713211a838833346622276c85543b0a5e,
  0xbab1c4ac95b293adabb5971e191a83886b3a3130367a190096b391a4a3b997cbc4c36e1941190096b394b0afba97171e212a88191a1e009da891a39fb99692a6,
  0x1a1e13410387545f42352320812100ae96b394b0afbac4acb2ab909c9ab99593ad91a4a0b597c39e191e83886b053331307c5969060500ae96b394b0af91a4a0,
  0x7a81352b89847c012e164d1600c4a7b993adab95b294b0aeb597c3aa3320827c7a812b2a00cb9d96b3afb992a699909c9bbac9c3c2a9c4a795b294b0aeb59705,
  0x96afca9594aebab8c2b18984382f00a99c999ba6a892c4cbb0b5c3aa96afca94aeba95b2adabb9979dc2acc9a291a0909a98b89313217527051a232a5f0a5319,
  0xa8a9ae9ccbc492a69b9994a1ca96a3ba9d909a98b8c2acc9aa91a4a0b595b293adabb997c3a21e1319051a217523272a5f0a53162f1170014d2e2d697c140100,
  0x94afa8a6b996919f909998ba92cbc4c31e130128024103744a270100a4a891a39fbacbc496b3b0af9792a6909b99b994c39d01281e136f671a278753020200af,
  0x93ab909c9ab9956b833133590300b094afa8a6ad96b3a4a3b597cab89f99ba92c9c2cbc4c391a0909a98b993011e1387741a2426276b6c684a31180a4e02009d,
  0x9793ab909c9ab995c39e011e0228055f424f333531857c59060200cbc3c49e91a4a396b394b0afb5970228011e0a031a076c850f0500ad91a4a0b294b0aeba97,
  0x98ca909cbab8c4aa94b0aeb9c9c3c295b293adabb597131e0102346f671a23276c852a370a095f4f3d622c823c7a0100ae9b91a098bac9c296b394b0afb5b2ad,
  0x193ab909c9ab595c3a228824a4f316a021d4c57140500919f9892a69b9994c3a2c4aa0193ab909c9ab5954852142c57020092a89fa9a4a396b3afcb9b91a09a,
  0x91a39fba9628870506530767080500c3c4cb41340800c3c4cb27250700b5b690b401bbbcc0c6c7cbbebf080c630600aeb094b29f9992baada4b997c4a591a098,
  0xb9926e6a0831674f0706490a009fc0bcb6c1bdbb01b4b7b5c8c7c592a69b999491a0909a98ba93bfa5cf474b63640b544f1b0900b3b0af97a6909b99b99492a8,
  0xb49a9c90ab9397adb2ba9bae94a3a491b396a2beb9b0af0509cccd0a0b87820833126f5fce7956040400bea1cc0d0b00b3ada497a8a396a09aba93919f909998,
  0xa3a4b3afa8a6969f99ba9294ae9c9b9591a0909a98b993c3a7041a6f086b3174074a065e034e02051f020093ab9a0194ae909c9bb595c4aa575c2c05009ebf95,
  0x28545f076608881a6a044852152b570400c4a91a232a040002170300041a02020094ba999b90a69296b99fa391a897a4b36f08022809030b066654070200ad97,
  0xc3aa0193ab909c9ab59504064e3128490775086e1a7d4852152b570500aea8a396b3b0afba03ada4a0b997919f9892a69b9994c402a2c3aa0193ab909c9ab595,
  0xb3a3b9baa9c3a591a4a095b293adabb597c402a2280406494e073175086e1a7d05221c697a150400a8afa3a4b39697baadb2b9a003919f9892a69b9994c402a2,
  0xa102bf01c41005cc0e050095b99cae04a7c4a292a6909b99ba9401bf02a1335e0620155405cc0e0900bb919098b5b4cf5005009f99909a9894af92a8a60396,
  0x9b900497a3a491b303959caeb0b2835f1a066e530807750a00b20401ae9cb595b3b0af97a6909b99ba940392a891a39fb99633825e1a06095c05885408076609,
  0x9893bb0194909bb5b4bfaa090a050b065a02cf4b60290200bf02a1cc0e0200b50192a6990494ae909c9bb995c3a7090a055c535e1f0b0096baa6a892af94b999,
  0x50705000594ba999b90a69201540500050605000295b99b9c90ae94045e050002330200010a0200010501000294b5999b90a69201520100ab9cba9591a09a,
  0x50196b99fa391a89203660100010801000297baafb094b39601880100021a02000297b9aeb094b295048202
]
private def cert3 : Certificate := ⟨8, 8, 255, 63, 117, 65, [0x906842ac215410a9085304140209e104e, 0x9f184f8827bc13dd090e84868242e1215, 0xb4485a0428c6145b0a2d0516428aa13eb, 0xc120608c2e5817240b9185c7c2d22168b, 0xd2d0695034a41a4a0c78063a031ce182c, 0xdde86ef037761ae40d6e06b6c35b41ad7, 0x1049880c84058202a1011076283b081d7a, 0x12108906444c4225c112d08948412a2094, 0x17ca0be4c4b2a258f12c68961448522423, 0x18180beac5f542fa917d30be945f322f98, 0x18870c42c621430ee18338c19860c43043, 0x18fe0c660632e319618c98c61c6220310f, 0x1ab10d3e869f234f51a4b8d258650e320f, 0x1bb20dc286e1237081b828d6846b40359c, 0x1e698ecb4749839e41cf18e77c721437bf, 0x20018fae07be83d9a1ecc8f6607b2a3d94, 0x2055902a8815240a6204e101088082403d, 0x69ba920388d444557226d90aac82c04105, 0x69beb4df1a6f6d37a69bcb4de1a6eed376, 0x69c2b4e11a706d38269c0b4e01a6fed37e, 0x69c6b4e31a716d38a69c4b4e21a70ed386, 0x69cab4e51a726d39269c8b4e41a71ed38e, 0x69fa34fcda7e4d3f169f834e61a72ed396, 0x6a0935045a820d40e6a06b5031a7ecd3f5, 0x6a0eb5069a832d4176a0b35055a828d413, 0x4f7827b833dbf9edf35081a83ed41e], c_3_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close3 : Refutes (483585, 1564320, []) :=
  check_sound (c := cert3) (by decide +kernel)
private def c_4_0 : List Nat := [
  0x4d00201018207c3e0077bc196ee7abd9f69a4d0003c204dc8800ef78b2ddcf57bbf1369b004120d081008000fd7fc203c1e00335dcd26a329b4cb3399c00cc77349a6ca6cb2cc462,
  0x35e0c0502801ccfa2110800cc7a349a6ca6cb2ccc6600341e8d96eb2dc4cc47a3c00df7d0884400773c5a4ca65bdcd86c003cde8cb7840a07094e26c00fd7f41c3a1d00269361f,
  0x3620c0a050019af46935194da659acd60079bd1b2cb6642520900037df22110801e6f46d32d9b0949a4c010d912683a9b0f9b0ce621123ccc4202a5d2e00773c5bacb683dd2e97,
  0x783c006d8a1b400ee7934994cb7c1b4da009125c3e920f801a2f46d37996e766a4924004d076450d3119d2e9310a40d69b0f9b014991787c00e37d0bc5e00773c5bccb68bdd3299,
  0x339e8d36ab29c0cc3983c00fd7f41c160b003f5ff080603000ef78b29dcf57bbf1160e0003c1a0e4603400f37a329e10281c25188c004120b0707038010080c101a0d004120d08,
  0x74339027c003720c1b0d801e6f46a3299b093f9cc00cf7a351acca72b34f8220007cdb0d06838186c339884466078e828730a001dcf16ab299cf7421cc00db830502800723e8743a,
  0x6e3e82c1600052141f00434281400188ce1f36834d80e0602c2822399ac36213e1e4e43e0a001c9051f0f800ce79b4daaca70330e4720033de2d46b329cacd3c9e400cf78b55acca,
  0x66bc2050384ac4e600824160e47238020101821188c00773c9cacd67be15c72003f5ff082a95400ef78b3ddcf57bbf1866c003b9e2e566b3deead33800281f8598800db7d0444200,
  0x1289400cd78b49a8ca6d32cd2690033de8d56b329d0ce419fc00140f9ac44161083c8c1b16190e600663c5a4d365365966432001c306160b000628619cd855391188e7323001e6f4,
  0x381c000140f9c8dc1039001b6f90804000f37a34994cb849b8dc0079bd1aaca674250c720007c286239884fe0f0b430d21b339b090553906c010483420904800190d22534801bf06,
  0x3880036663992c48293a92c00cf77b51acca72b34ee7500385fe2914801beff1209000ef78b4d94cc7e1d4960083c16090180426070278339e8f325929804a00339e2d36ab29c0cc,
  0x78b35dcf57bbf1607d003b9e2d465335ee7d390003666399fc9625161e496000d9c8fe6638128960b389dc5c4b00386102e170019ef26ab5994e867208ee00673c9a6d5653819871,
  0x4120b072b95c00f37a33de10281c25888300386002a15001def0663b9eaf67da95040077bc598ee7abddf8a6408019cef69b5594e0661bcde00723fc783c003f5ff082291400ef,
  0x8311036003986ccc4b058684a7005801c9061f868001f0a1cc963a0d998d279391f6311522890791637c5d0282160a906570d1e8dc0b058019ef26a35994e5669e8f4006e414341a,
  0x258c8640071c10643200345e4e975339dad05d92c00ee7938998d07c28c92007ebfe104922001aefa0080400ef78b5594ce7e2147e006bc200c0600345e2e975339dad05d0a800e6,
  0x68bc9cae766bb19eaa2b001b0fa04020001f0a084901a3e1c04a8f0d8a8647a1f8c8003f2ba0cac3f004120d082c158010080c10ac3f000503e70058300c0e1fc623e01224824249,
  0x58e86479391f47f188a8208a3c3d15a2c110601a2e01219bc92571801800e37e8c0600068bbdd2ea673b5a0b92b801ccff2190c00cb6f375a0ed673a9d2f468be9b6965e0442200,
  0x1b0d801048342072390007c28210324816080702488322b9c0780219a3c8a0071c1866330035dfe0201001def175339a2fc5f8f0010483420983200361fe09048023008040003e14,
  0x2391c00172a160d24723801e6f472b359f09579a400cd79349a8ca6d32cd458003f5fd072a15000dc7e85c2e0068bbdbade65bb5a0942b0007236408be331d8d46e384c003f5ff08,
  0x34984965d350d446902c0743a006fbf44623003f5fd071a8d400ef78b8998d07e290d4008241a105d2e802090684184c20068bbdcae766bb19ea834801def17633da2fc611540055,
  0x7a381c4cc74b394045000503e0b10819240807030131e229c4ee3f3c9311e022b11c3a381b9b80c0079bd198f08140e12a7370020101820dc6e00824160e381c000ac8f3b8fce255,
  0x268e000d17a3a1d4ce7633d6a2300050ee3f3c9588e6c0ea48401610001a2f472b9d9aec67aac4000349dc7e553881816083093096452e8dcc81d3508046580e8007037370dc00d0,
  0x6dbf424120007c28560302cee3f3c88090580b87422230d874004230814a41b3c86c00eb83148a40077bc5a0ee7abddf8c630800023821134840067bb9a8d6653959a7626801d6fa,
  0x261c4844a179c0c8330e801def168bb9eaf77e320c800773c9a6ca663e0e84200345e8e975339dad05e0e400062b9583a4a091c040370e80072371b80198f26934d94d9659944000,
  0x2b15c263e0c1c0aa6009802090583980c00068bcdb4de65b9d9a9138001b8ff0c06000db7f04c260079bd1c0cc67425426500341e4e071331d2ce4f930000b0601a3c1d010e48a08,
  0x302c3a090888c041b49030260031050181630c30024d06000ba05291e4f84a2593026300c0787c6c06058da0c003bde2d66533df8881f001a0ef6cb7596e26623460001a8d86065,
  0x303416000f85016060983a311f04480222300c8418180d9247c37290740c00773c5c4cc683dd441d003adfe4e0d801faff8416830000a07c0c0b0983810230886c1892060003e14,
  0x66bb19ea90e801c2fd1406c00060a02c30020286cea0c218392416230fcf4770983000e47e8ec26000302c142a251dc963f069541c007ebfe105e068019eef6ab5994e8672001800,
  0x1d801fafe83964680071c20682800345e2e875339d8cf5983800060581404180608c140e15128e2771f86c3a1e0b830000b2385c90580b80198ef6934d94d96598c3c0068bc5cae7,
  0x67be10e3e0002c281f228e47e0e251c4502e258d0763e238410648168b400e1838b45a00683cdb2dd65b89988e24001d7012811c00f37a3a59cd084af87c0079bd1a0f08140e12c7,
  0x7a3a19ccf81adc98006bc000603003ae004f200000c0426138a04002001c9072010000f37a3a19ccf84ae0a00067bcda8d6653959a7b27001d7052893000d7828100800773c9acca,
  0x1e0245a6f18801c6ff188b4000b030307245040285a7a1f1dc940e150105827212046c0c00385f427138000c041d900064c270f40800724047a3d0033de0d46b329cacd3c13800f0,
  0x302c280c108451e0a188c8e2771b8d8502e1fa04962f1a0f0763d23855062e00371f2150a801e6f46eb2da1094c0f400ee78bb19ed17bb0478000a07c0c0b08828428f070fcee44,
  0x72420823400341e2e071331d2ce4f078000617060040c1912c340a0f180681a003cde8d17840a0709648d0010080c10be1e0007c280b191dc7e711087434920695436170f068001f,
  0xa801c3011585c00060580862050607888373883000ef78ba59cd07e2f418000587c0c14060845c0501068541e050dd24711d0d0867a3a9f47817010019aef6935194da659a07800,
  0x663a59c9d0a800161f0a008420c191c46e1508a3c6c283512c341b1d830010482c1cb81b0040203042d868001f05818280c191dc7e711b8840405309a86a1b1b1b9206c0b8547083,
  0x500ce242250a81c3f3d0f80827018000c0c1c8281045010dc6c2818055026a17990121a018ec364b15848060068bc9bade65bb5a09515801def0653b9eaf67da283400683bdc0e2,
  0x66be0fc020001816140f80818030298402041c08c142a041281a713b92c6e6a1a8d8dc650b84106480480400eb8394c120077bc5dad068bf18a080018a184d020000c0b060e48a08,
  0x4081800010a07ccc0f108140003020522c030000a30040000829150180028010581004163309c84371b20404000a07c020b111fc74210119868033880800df840980600773c9a8ca,
  0x3f8847517031c44044190d0f43f0415106090501d360c0801c00d179ba1d4ce7633d680c00361f20703801b9010c82800f37a35994cf84a24120077bc5d0ce67bf16c08000146e36,
  0xc04040f8162f1088c48102c04918ce25010007113048001605031c50229041283c5d29124d83804000883204078a4080002404148780800020a43812000182c0204010503e22,
  0xb0200004009ac02000181c0a04408b01004000080a25198741000038080a29120b4d2040000808051780c00020a07c22020001c040200188050c0180800051c09c0c490c174c203,
  0x1001a2ef743a99cec67ac8080002014042d01000120a040301000773bdcacd67bd5580c00020c50c050000805038a412000200d0204000100a07160100008038108c04000042807,
  0x40080203098040003059c406000082cf401000040e040280400dc840700a000182c40040000c0c03000081204
]
private def cert4 : Certificate := ⟨9, 9, 511, 63, 306, 32, [0x8530429420b21057082b0414420a0104b, 0x9ee8487c243c1218090b04854216410ab, 0xa2d8516428ac145509f504f8827c213de, 0xb4985a302d1416890a320518828c2145d, 0xc110607c2e5a172b0b9205c882e3e171e, 0xc730638c305a182c0c1586098304a1824, 0xd2d8695434a61a520c78863bc31da18e8, 0xd7206b8c35c41ade0d6e06b6835ae1a5c, 0xec60762c3b0a1d830de206ef437701ae5, 0x104b88258412a2090101a080cc405a202b, 0x11320898c44ba225b112d082744138209b, 0x12cb096404b1c242b12150909048442421, 0x17d30be945f322f9717cb0be505f262597, 0x18320c1886088303318190beac5f522fa8, 0x18860c42c621430e2186f0c19c60cc3065, 0x18c98c62062ee317618880c43c621c310d, 0x193d8c9dc6420320318ff0c660632c3195, 0x1ab18d3e869f234f51a5a0d25c692c3288, 0x1bb28dd4c6e1437081b828d7f06b4235a0, 0x1cf20e78873c239df1c940e42c721437ae, 0x1eca8f3c479a83cd31d908ec7476383a4d, 0x20020f7d47bc83de31ef08f6687b303d97, 0x204e9025c812040422020900fc807a4021, 0x216490550820c40f92055902a4815040a6, 0x240791b008d46454b227c913708708437f, 0x69bdb4de9a6f2d37869bbb4dd9a6ea482c, 0x69c1b4e09a702d38069bfb4df9a6fad37c, 0x69c5b4e29a712d38869c3b4e19a70ad384, 0x69c9b4e49a722d39069c7b4e39a71ad38c, 0x69f934fc5a7e0d39869cbb4e59a72ad394, 0x6a07b5039a81ad40c69fb34fd5a7e8d3f3, 0x6a0bb5059a82ad4146a09b5049a822d410, 0x6a0fb5079a83ad41c6a0db5069a832d418, 0x9ef1cf77e7bb93ddb9ede4f6ea7b72d420, 0x9f31cf80e7c033dfe9efecf7aa7bd13de6, 0x9f44cfa1a7cdf3e6e9f354f99e7ccd3e65, 0x13e8b], c_4_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close4 : Refutes (483585, 913312, []) :=
  check_sound (c := cert4) (by decide +kernel)
private def c_5_0 : List Nat := [
  0xabc5b3b2d1acb5d8d2aeccd7c0ded5d3cbcfcdd6b8e5e0dfa8b6a7b0afd0a93d2d283063fd6a120ca52c4d8213314efe00d7b5f508fd00d2aba7b2cccbf46464,
  0xb4e0b5ded5d3cbcfabc7c6cde5d7d6dfb8adcaa8bbbad0ae4a040ca493744716754c00dadce4cdcfaecbd3d5deccd2d8dfe0e5d6d74a4ca5a64b4a00bee4dcda,
  0xdacaa8bbbad0aed8d3d2cbadcdcce5d7d64a2d4b597e086a040c9374a2164875a3470800c8e4dcdaabc5b3b2d1acd8d3d2cba7cdccd7b54248634c6af5084c00,
  0xb2b0a9bfbdd1d8d2a7adcaabc7c6cce0b5e4dcdaded5d3cbaecfcd643d5660fe597efd4c6a920c084ba60800c0b2b0a9bfbdd1a7b4e0b5abc7c6decfdfb8e4dc,
  0x88e95452842594cee0f0213a3510443665b350800b4d8d2adccd7c8ded5d3cbcfcdd6c1e5e0dfaac2a7b3b1d0ac6a1204a3415aa132465c4c00acb3c5d6d7e5,
  0xd7d6e5e0dfd8d3d2cba7cdcc0f126a4c00c9c5cac7c6aee4dabedca9bdb0d1e5d7d6b8d3d2cbada8b7afd0b4e0c8d8abb2ccaac2a7b3b1cdacdfc16456603d,
  0x5276493323808a250100b3acc9c5cac7aebedcc8a9bda7b2b0d1dbadabc6d0cce5b4086756608e9528425997060600d8d3cdd9d4d2cba7cecce1dfdd6a6b1166,
  0x679a076a6b110600bdb5c6c7b4d6d0b2abdbb8b6b0b7a7b1afcaa8bbbad1aee5dfd7c1dcada9bfd8d3d2cbaacdcce0bc086766f5f6079401f7ee4c645606144f,
  0x504b339c5d181d780600b8d7a9d1afb0a7b6a8abb2bdc0dcccd0db566408674c66eef501062d594f140100b2dbaeabc7d0d6b5d8d3cdd9d4d2cba7cecce1dfdd,
  0x700dadce4cdcfa8cbd3d5deccd2d8b8e0ab06e69d17797a1e0600d6c9c5dbccb7afcbdcdad7c1abc7aac2a7b3b1d1ace4b8e5b9e3aea8bbd0cf4a3d148d9aee,
  0x800b6b0a8b7a7b1afd1aaaec7dcc0dbabbdd0d7d6e5e0dfd8d3d2cba9cdcc4a064f52073d9a2d7f2f31810600a9bdb2b0aba8b7a7b1afcbaad7bce6f4555022,
  0x11182c2722831100ded5cfd8d3d2cba9cdcce4dcda8281301800bec0e0bcacc9aac4c2cdae292e25841100acc9c5aec7e5bedcc0dbaba9bdd0cc4a8d9a2a2d7f,
  0xabc7c5cdae9d2318292e8c2a00c0d7beacc9aac4c2cbae2c27f5f383e9f2e7f1eff02300a8bbb7acc9aac4c2d0aee5b971851d1d00aecbc2c4aac9acbcd7bec0,
  0x800c5b3a9bdb2b0a8b7a7b1afd1e1dddfc1d9d4d2cbabceccbee0c0acc9aac4c2cdae4a0663590811521d2a3f359e2318292e840600d8d3d2cbccbee0c0acc9,
  0xd1e1b5e5c3acc9aac4c2d0ae59953f9b680a4346296e18161c2f4e6f520d39851100a7b3b1acc9aac4c2cdaeddb55b840a0a00bedcc8abc6a9bfbdccad28427b,
  0xb2a7bda9aed1c6c7caadd8d3d2cbcde5d7d6dbacabc5d0cc069559088fa01144901d00c6cabdddc7e2abb2cec8becddfb8e0b9d7d6b0a9bfbab6ada8b7a7b1af,
  0xaee1b511069559084346296e90187c163f2f354e9b68710d0d00b0b2a7aed1c7cac8e5dfe0bedbacc5d0ccabc6a9bfbdcdad069559081d434629907c111100b0,
  0xbcd7b9aac4a8bbb7d1ae06955908110da02741186d2519720d00cac8e0bebadbacc5ccc6bfbdcdadb8dde5d7d6dfc1b6b0afa9c7e2aba7b2d1ceaac4a8bbb7d0,
  0xb6a7b0afa9adcaa8bbbad1ae064f76080800d8d3d2cbcde0dfe5d7d6dbacabc5d0cc8fa04044901100cac7c6bda7b2b0abd8d3d2accdccbec8a9bfbab6cbade0,
  0x140800e4dcdaded5cfd8d3d2cbcccde5d7d6c9c7aeabc5a7b3b2d0acdfb50d1145a144081d9d8c613d8d620b1100dcd7b9e0b8d8d3d2cba8cdcc1a1917791d00,
  0x88e86e6f45f9d07e8504fea17eb79eced0d00cccdabcbd2d3d8dfe0e5d6d7d0c5acdb0d114608903d409d0800e0dcb9d8d3d2cba8cdccd7b8110d081c1a79e6,
  0x7625377c0600a8b7a7b1afcbaaee501a00ded5cfd8d3d2cbaacdcce4dcda8b8a3b1100c2c4aec7c9c5b3b2acabb7b1aab6a7b0afd1a9e0b8d8d3d2cba8cdcc06,
  0xdadce4d7d6e5e0dfded5d3cba7cfcd0106100f126c0800adcdbdbfa9c6abc3e0bcaed1babba8caafb0a7b6b8d7c1c5c7c9acc2c4aa0608868e0d3311361a144f,
  0xdae4b5cadbaec7ccded5d3cbcfcddcb4d7d6b8e5e0dfabc6bfbdd1ada8b6a7b0afd0a9e60106104a09fd929a6c033d13127e4e0d1d00dfe0e5d6d72f31180d00,
  0xace0b4d7c8d8d3d2cbadcdcc060103106c5a0441a32a00aac4c2acc9c7c5d7b8caa8bbbad1aec1e0c3dcb4d8adabc6cdcce60601868e33141176363703962800,
  0x2d00e5b8d1a8b7a7b1afd0aadcd6c1cac7aeabc6a9bfbdccadd7b41d28e60806013d1395510332927bfcfb2af5f602faf7f9f82a00dae4dcded5cfaac2a7b3b1,
  0xd6c1d8d3cdd9d4d2cbabcecce1dfdd1d1a08625c329d9e3f2800abc5a7b3b2d0ac081d282a622d1d00dadce4cccdaccbd2d3d8cfd5dedfe0e5d6d74446a1a045,
  0xc0cac7ccaeabc6a9bfbdd1addcb4282d1d1aee4deff0f1f206012af33d8e092c927e030300d8d3cdd9d4d2cbabcecce1dfdd9d9e3f2a00c5b2aac2a7b3b1d0ac,
  0xb0bea7b3b2cbd6c0dbd0ccdcb5aac4c2acc9abc7c5d1aed7c10106081deeef1a4df0f1f2282d0358265ff32b9a09868e330100cbafb0a7b6a8e5d6acc9c5b5d7,
  0xb8cabbbaaebfbddeabc6e0bcdcdac3a8b6b0afd1a9d8d3d2adcdcce4d7b4d5aaa7b1cfcb868e343e338a1a361476377c982548384fa305025e0300a8b6afa9bd,
  0x106c0600aec7e4b5e3abb2d0ded5d3cba7cfcde5e0dffd4a9c0e696c120600dadce4cdcfadcbd3d5deccd2d8dfe0e5d6d74749a3a4480500c4c2acc9c7c501c1,
  0xdcdae5e0dfdbaeaac4d0cc034a06635d3e34339c8a4b3c890600aec7ca01c6bfd1ada9bdb2b0d0abe5e0dfe4dcdaded5d3cba7cfcd4a9405fd063e7e0d584c12,
  0x45083352151479171c8c610b0800d7b8a8b7a7b1afd1dc01c1dbacaac2d0cce5e0df1a14523411883c0800c5b2c2a7b3b1d1ac01d7c1e3abc7cfd8d3d2cbcde4,
  0xa7b2b0d1abc6a9bfbdd0ad062d8d4a089559050d7d0800e3d0cfe4dac1b7b1afd1aadc01d7d8d3d2cba8ccb8e0b9c9c7aeabc5a7b3b2cdacdfb5062d8d623e91,
  0xa9bdb0abc5a7b3b2d0acd6be06f4e64d5f5862260800acd0b2b3a7c5ab062d6208090600cdcfa7cbd3d5dedadce4dfe0e5d6d74c0f12106c0900c5c9accac7ae,
  0x8090727594f3e159f79170600c5b2c2b3b1ace4daded5d3cbabcfb6a7b0afd1a9c1e0dc01b8d8aaa8b7cdcc080906635d3e34079f4f361715730700cbafb6a8,
  0xf45f4d016359270700e4dcda01e5e0df06ded5d3cbabcfcd3e409f0100c5b3acd7bebdb2b6a7b0afd1a9e4dadc01ded5abcfd8d3d2cba8cdcce0b806e6f45f4d,
  0xadd606b8d7bcb7a7b1afd1aae5e0dfd8d2ccded5d3cba8cfcde4dcda073d590d632395056f131a225220797a1e0800a8b6afcbc5b3aca9bda7b2b0d1abd7bee6,
  0xc0abc7c5cddf06c1acc9aac4c2d0ae073d63590d0818290b136f05954a2e8c84352d850700a8b6a7b0afcba9ee4d0b00acb3c5b0b2bdcaabc7c6aea9bfbab6d0,
  0xaad0afb1a7b7a808c106d6e5e0dfe6135132113c0e00bdb2aba8b6a7b0afd0a9d6b8e6584e13090007090800e5d7b3bda7b2b0bed6b8a9bfa8bab6adcac6d1e0,
  0xd327e05754a030e72195a020f8743a4a3480200b8aad0afb1b7a808d1d6d7e506c1dfbcc6bfada9bda7b2b0cdabe007b4e63d090d7e135135247c57040f00b8,
  0xd0002ee0900021a0500e6020200dadce4cccdadcbd2d3d8cfd5dec8e0c2aaacb407d7b1b3a7b9aed1b7bba8c4d0bacabdbfa9c6abc106d6af08e5b813093d51,
  0x7b553740c0f00dadce4cdcfa8cb02d3d5deccd2d8dfe0e520797a1e0e00020b0b00aed1c5c7abc9ac038e010300d8d2ccded5d309cba7cfcde4dcda076a6c10,
  0xc1bc0ba9d0afb0b608d1b7bba8c4aa05d6d7e5df06b8d309a7b2cbadcaabc7c6cdaee007b53a214e0e72320f1665930c1000d30902a7afcbadcaa8bbbacdaee0,
  0x2c1300d8d2ccded5d312cbaecfcde4dcda11a5a64b130011b5070de00c120008aac2a7b3b1d0acd60605c1e00d07b4adcaabc7c6d1ae032d5c32100104951100,
  0x770200c1e5d605bc08b6a7b0afd0b5e007b40daac4a8bbb7c6a9bfbdd1addf06b8d70bc0d3aeabc7cdcb323a21014e0e72100c04707e162c99140013c00b11d7,
  0xa8bbb7cdaee00d07b5145c2d02700c030200b3c2aad0b1b708e1dd06b8dfb9d40209a7afcbacc9abc7c5cde00d07b5e2aea8bbd1ce14510e5c1f161b548c0a0c,
  0x12adcaabc7c6cdaedf06b80102517e040f93160100df0602c1e00d07b4d312aec7cdcbabc6a9bfbdd1add7110bc001103504997e2c020008c2a7b3b1d0acaac4,
  0x2aecdc6c7abcaad1293020002110f030002b4070de004020002add1bdbfa9c6ab137e02000106d6d7e53d020008a8b7a7b1afd0aaa9bfbdd113e00d07b411,
  0x302b80106df16010001aad0afb1a7b7a80851010001c10506d63201
]
private def cert5 : Certificate := ⟨8, 8, 255, 63, 106, 68, [0x8530429420b41059082a041402096104a, 0x90b04834216810b10857842b8215810ab, 0x9f604f9c27cc13e309ef04f74243a1219, 0xb4885a342d1414650a2f8517828b61456, 0xc120607c303c17280b9385c902e3e171e, 0xd298692831d818e80c7186388305c1828, 0xde306f0435c01adf0d6e06b5c35ac1a5a, 0x1019080b8405620220ec50760c3af41bc7, 0x12110906444c4225b112908264412a2090, 0x17d28be645f302f9312ca896384b0a2429, 0x18330c18c60c4306118190c0c45f562faa, 0x18c98c64862ee311018878c43062143067, 0x19068c814640431fd18fe0c660632e3194, 0x1ace8d3e469ec34f41a4e0d25c692c320e, 0x1bdf0def46e1437091b830d7b86b4235a0, 0x1d8d8e90873c839e31cf00e77c7220390a, 0x1ef50f7887b343d991ecb0f65079b23cd3, 0x20491023c80844041201f1002480063eae, 0x207f103ec81f040ab20551029c814c409b, 0x226d90ac4855842ab20af9057882ac414e, 0x69bb34dd49028480e235411a888aa044e1, 0x69bf34df5a6f8d37b69bd34de5a6f0d377, 0x69c334e15a708d38369c134e05a700d37f, 0x69c734e35a718d38b69c534e25a710d387, 0x69cb34e55a728d39369c934e45a720d38f, 0x69fab4fd1a7e6d3f269f8b4fc1a730d397, 0x6a0935045a820d40f6a0735035a818d3f6, 0x6a0d35065a830d4176a0b35055a828d413, 0x9ef1cf78a7bc2d4206a0fb5079a83ad41c, 0x9f044f8167c073ded9ef5cf7a67bcb3de4, 0x9f484fa3a7d193e8b9f23cf83e7c1b3e0a, 0x9f4d4fa627d2b3e93], c_5_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close5 : Refutes (483585, 1816224, []) :=
  check_sound (c := cert5) (by decide +kernel)
private def c_6_0 : List Nat := [
  0xe10800e00dfdce6e3e0dbd6d50f11800f00d9dae9ea52505400dfdce6e3e0e2dedb5254b55200dfdce6e3e0dbd6d55254b4ea00f601f70100d9c0f9eaf80101,
  0xb04f00e1e0e4dddce2dedb3d3bb3f900dddce4e1e0dbd6d5585abef800e9dad9f63af700e5cf11aef600dfdce6e3e0e2dedb3c3eb3110001d5d6dbe0e1e4dcdd,
  0x4aa000c0d6d5e2dee9d9cdc6dad0d7d4e0dcc4dbc9f10204a4a5168b33b70a07a0a000f0f2f100f0d6d5f1f000d5d6f0f00001c5e8c2e9d3e5d10e0f6f744ff9,
  0x626810797f4aa000c2d1c501e9dad9546b3af74f4f00d9dae9c2c3c501d8c8cfc70e7cf85067544fa011924f00cbc1ccdad8c3d501c5ddd3775c1b7cf8a0757a,
  0xcbe1d3e0c0cfc7c8ccc6e4dddc107c1e28b3be214df582f404908351f000f0f3b700ccdbd6d5e6dccbdfced701c1cfc2e4e1e0c3e8c5ddd3606a617a802f1e29,
  0xcae5c7c8cccdd7c6e4d2e0dcc4e8c9d6d4e2dedbe9dad9f1107c63b7f0ac212bb3be3c4a8102149883888d16450a07a3b6bd550700c501d8dfcee2dedbd6d5e3,
  0xc1ccc301c5d1c2e9d9dacb0f606a6b3a1b070700c2cfcce8c3d801c1e4e1e0e6dfdcdbd6d5a0f1606a10796307302fac0700c1c501d8e3cbe1ced5e6dfd3c0dd,
  0xc0dbd6d5d3dfddcee8c10e7c070f042cbe4bb32928662900c3c1c8ccc6dcc05d8102b30001d3c8ccc6e3e1cee8c10e0f4e822c2b662c00dbd6d501f180a000cf,
  0xd8dfd3ddced501c1c8ccc6dcc00e634b286181024b00cbe1e4ddccc6e0a0c8c7e3dcc0dbd6d5c3cfc2dfd30754223d3b830491964e02be684b2c00c501d8e0a0,
  0xcb07542992836b0e0f2c22f9661a4b2900e3e0e6dfdce2dedb312fad4b00c5d801c1cfc7e0a0c0dbd6d5e3d3e1cec8ccc607540e7c632c92044bbe4e2b822c00,
  0xd5d6dbe0e3e6dcdf3c3e11b23a4f00c3dad3d701c5dfdce6e3e0dbd6d55476487b595bbe2c0001c5d1e8c20f0e4f6f74292900c2d1c501c6ccc7cfc8e4e8c1d9,
  0x590b10b1b6bc3568495e272aad0b00dddbd6d5e1c408f1bc0b0800c3c1c8ccc6e9c05f84065f00d701c5d1c2dfdce6e3e0dbd6d56b7bf76f595bbe6300d9dae9,
  0x35ac00e3e0e6dfdcdbd6d5312fac3500d9e901c9cdc6dad2504b5f0b8b401000d8c5e6dfc4e4e1e8d1d4d6d5ddd0cfc2d3c3ccc1dce0cee2dedbf8b87c087a80,
  0xdad2d8d46b54297b2c765e69f8504f7c63b110f91aacb6038b40b8080800dfe3c0d6d5e2dedbe9dad9f10305a4a5160300c1d501c5dcce617a27b600d701c162,
  0x1b35623c00c2e9d6d501e5c7e3c0e6dfdce2dedb0f73030680980518a52900d701c2dfdce6e3e0dbd6d5713c3eb21000d7ccc1c3cfc2e901c5e8d1d9cbc9cdc6,
  0x3e6b765e6927f91a5f0b643f068a6300d7c8ccc6c1d501c5dcce0f7b62358503617a273e00c3ccc1dacb103c60ac1b3c00e9d9c8ccc6dacbd701c10f3a112985,
  0x3c7b6a93f83e037a59b16349685d753b27291a655f0b063f8a0700c7c8d5dfe6d1c5e8d7ccc3cfc2dccecb01dec1d9d2e9c0c9cdc608077bf83c6a93037a59b1,
  0x1a65068ea5183e00f9293c00c5d1c3cfc2086f6a2c0b00c2cfc33c4f54690800d7c8c7c5e6dfe8d1d3cfc2ccd5c3e4dddccecbe5c101e9c0d9d2c9cdc66b0807,
  0x2fa76500d501c1e2dedbd9cb61ad1a6300c1d501c3d9cbe8cce1e0e4dddce2dedb545c751a514ba7302ead6200a0e3d701d9cbc1e9c0e5c6e2dedbe6dfdc0562,
  0xe0c5d1c2e2dedb0503543e6247653130a753913d6d492abf4c00cee0d3c8ccc62a4c822a00d3dccec3ccc149275d4900c8c6e1e0e4dde6dfdce8cc548253632e,
  0xd501c2e4dddc5493033c71703b3c00c0a0e6e3e4e1e0e8cc3c0503543e4c65623130a73c00e1e0e4dddce2dedb5351b56200c0a0d907d3e6e3e8ccc8cfc7e4e1,
  0xcbe6e3e0c9c6ccd9d0e9c4e8cddde1d2dbd6d561631a318aa7320dab4143bc3100e5c5dcced501dec1d9cb7e2761641a6400c3e5c8e9c0789d064c00c8cfc7d7,
  0xcbe0e1d5d6dbcfc3c2d1c5e6dfdccee8ccddd3e7e5d4e4d03b6c683db222f9312f27a74a32bbba382700d9d0e9c4e8cddde1d2dbd6d5320dab4143bc320001c1,
  0x400c42bc3100e9dad9ac4b2d2f0001d7c1ccddc3e0e1e4d5d6e3a0c5d1c2c8cfdbc7e6dfdc07d3c0e9dad9693d3bb2f95e7603056c9196184c47640627502700,
  0xaabd9e30568f9f19270010f71000c4dfc2cfc3d5d6dba0e3d2dac6cdc9c7c8dcdde4c1cc01d73c765e693b27932f8b400c31bc68090900dae3a0c4dfd2dbd6d5,
  0xd6cdd9cae2c9e5c8e8c6e4e1e03550548b400d0c86a81230a19d8f191900c8ccd9cadad2e9e3a0c4cde2dedbd6e6dfdce8c6d7c9e4e1e050844b5f128b400d0c,
  0x10765eb1502f788b400d0cbcb9565aba1000d701ccc1dac3c5d1c2d9cee3a0e9c0e2dedbe5c8e6dfdc54765e5078106f2725190506a59d181000dad2e9e3a0c4,
  0x2700c5d1c2e2dedb196d492abf1c00cfc2c3ccc1dccb685d1c1900c8cfc707d701ccc1e8d1d9c3c9cdc6dad2e9e3a0c4dbd6d5e2e6dfdce4e1e0e5d40993542c,
  0xd9fb162700c0a0e3e8e1e4ddc7c8c3cfc207d3e6dfc9cdc6e0dcd0d6d5e2dedbd9d209050354af62535191b49c6847181c88273734bcbd3f1c00d701c271293e,
  0xcbdbd5c7d6e6dfdcdae2c9d907d3e9c0d1c2dec5695e7605030c871f0da4949e18554ca147066e7d640c00c0a0e3dad9e2c901e9c40c051627a1fa0d0d00e9da,
  0x35e69192f76050987301fab0d06a1a5184c503fafbc412700d7c1cc01e5c3d907d3d6c7d1c2dec55e76fa782747946e7d640d0001d7c1cccfc3e3a0c4cdc6e0,
  0xdcd6c7da07cae8d1dde1d3e2dedb0503919743ab302e639413b14a4dbf2900a0e301d7c2c1ccc3c6e4e1e0cbcdc0c9e2dee6dfdce9dad9e8cfdbd6d5ddd2100c,
  0xc2e9cfcbe0d0c8ccc6e5d9d2d7c9da07cae8d1dde1d3e2dedb05a5180903765e690c274c2f195047af291f3782a23f9f13b14a4dbf0900c0a0e3c8cfd2cde0e4,
  0x80b03030010030300a0e3d7ccc1cfc0e9dae5c3d907d3e0cb01d1c2dec5d6c605031c765e69090616780deb471fec6e7d8ced640300c0a0e3dcdfe601c1c3,
  0xc10605e8ccc6c8cfc7e1cb6f6a485c2666748291200900cfc3d3c2d1c506da07cad7c8e0a003c0e6dfdcdbd6d56f6a4854139b0418a4080003010f0600030e05,
  0xc301cec2d1c50607dad3e3e2d4c9cdc6e9d2e4e1e0e5ccd9cb6f6a485c26088b6667545774094e44b98746300ba61a0800e5cfaef90b00d3c301cec2d1c507da,
  0x4ba60c00cfc201c3ccc1dacb675c1b0b00084f0900c5d1c2d301c3da07cee80506c1e0a003c0ccc6c8cfc7e4cb6f6a7454485c26660804839222080005e8cfc1,
  0x8cbe5cc3a675054244ba61300d6d5e2dedbd9caa4a5121000e6dfdcd6d5e2dedbe9dad918a4a5160d00c1e80506c3d907d309cfe908cbe5cc60790b4762ae24,
  0xa003c0c7d6c6e308cb5719b03a67ee48602635ef8d04948c21190007d9dae9dfdce6e3e0e2dedb57595bbf1900d907d3080c540b1347f60b00c2cfc301d9dae9,
  0xcbc1ccc301d9e9c7cfdbd5c8e6dfdccdc6dad0e3d2d6c9ea3a11925c1ba49a188b33449e1a0019c50605e87f1900e509d1e9d9cfc201d306c3ccc1da07ced7e0,
  0xdde1cbe2c7d9cadbd6d5e6dcc9c6e9dfd2decd5c258075044a6c1dad209712a4188b4642a91700dae9cfc8d9cae2dedbe7c7e4dddcea3a11921a12a599171100,
  0x9c0a0e0c106e8e9dad9cfc208d80105c30319070b660c549204f650671177121100cad9dbdee2d5d6c0e0dc17f10204a4a5121200cec1cc01c3e0c0d3c5d1c2,
  0xd9c3cfd805d501c203080c5492040d10020b8b113a67727012170700dadfd0e3d2dbd6d5403644bc170001ccc6c8cfc7e3e1cbe8c10e0f82912120661200c7c8,
  0xcbe8c10e0f6772505283922322660b00ccc1e80506dd19d3e4e1e009df08cbc3c2c8cfc7dc03c060794a5392b31e689002020009c8c7e0a007dcc0c9cdc6e9da,
  0x39a31481901e0200d9dac201d8e80506c1dd19ce03c9cdc6e908d0e3dfd2e2dedb3a7212020b136628b30d8b394442bd0200c3d801c2e9dad9ccc6c8cfc7e6e4,
  0x200cb08dfc7cfc8c6ccca19ddc9e8d0e9d4e2d2e4c4a003e0d9dacde5d3c30605c109d7c001d1dcdbdebf58b03aee020492950bef60792d4a4b8e88160a45b9,
  0x506c1e0a0c0e11902ce030108c9cdc6e3d2130b66040d2b128b87440b000cc20105d87201000708d9dae93a0c000cd10709e5b007000219e0e1e45a0c000702,
  0x4c6cdc906880d000b064b060006cb0708e9240b000bc1ccc30660060001c003a0e00404000d08010312010005d31902e14d0d000bc30605e8790500070ce8,
  0x604d9dae916040004c70c09d795040004c6060be58e06000ece0219e12b020005c6cdc901890e0001ca1902e11501000dd20e05e445050004c7cfc809920e,
  0x201cd0b03e2aa01000dc4a003e00a030001d00708e939010005c90104e8a301
]
private def cert6 : Certificate := ⟨8, 8, 255, 63, 151, 68, [0x1339899c84bb625d512e9097444b9c25cb, 0x135709aa84d50267f133c899dc4cec2675, 0x13c309e104efe276813b209d844ec026b0, 0x13dc09edc4f6c27b413d989ec44f60278a, 0x14048a020500c280513e009ef44f7627ba, 0x14178a0ac5052282414078a0345018280b, 0x14398a1bc50dc286c14358a1a450d02831, 0x145e8a2f0515228a714518a28451382878, 0x14690a344519828c714630a310518428c0, 0x14780a38451b628d9146c0a35c51aa28d4, 0x14a80a52c525e2928147e8a3ec51ee28f5, 0x67efb3f799fb8cfda67ec8a56052ac2952, 0x6803b4019a004cfff67fc33fc99fe2cfef, 0x680e3406da034d018680b34055a018d009, 0x68283410da084d0406817b40b1a03ed01e, 0x684334211a102d07a683a341cda0e2d053, 0x6860342fda17ad0bb685d342e1a16ed0b6, 0x6871b4379a1b6d0cd68663430da184d0c1, 0x688434415a1fcd0fa687cb43a1a1cad0e4, 0x689f344e9a272d12c689134479a23ad10a, 0x68ef34751a3a2d17368b13452da290d145, 0x693d34931a492d2186903b47c1a3d4d1e6, 0x697cb4be1a5eed2e46969b4a41a4fed27d, 0x69fbb4cfda65cd31c6985b4c21a60cd303, 0x69ffb4ff9a7fad3fc69fdb4fe9a7f2d3f8, 0x6a03b5019a80ad4046a01b5009a802d400, 0x6a07b5039a81ad40c6a05b5029a812d408, 0x6a0bb5059a82ad4146a09b5049a822d410, 0x6a0fb5079a83ad41c6a0db5069a832d418, 0x9f86cfbb27dd73eab9f554fa9e7d4ad420, 0x9f984fcba7e5b3f179f8acfc4a7e233f10, 0x4fd4a7ea33f4f], c_6_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close6 : Refutes (746529, 1542064, []) :=
  check_sound (c := cert6) (by decide +kernel)
private def c_7_0 : List Nat := [
  0xccc9c8b993bcbbc7c4c37172190b00c3c4c7bbbc92b8c5c6ccb9c8c9c0c2cbc1ca0a0b62610c0a00c3c4c7bbbc96b9c8c9ccb8c5c6c0c2cbc1ca3435898a3634,
  0xa893a19b9aba94a3caa4929e9dbbc1a0cbc2c097b496b2b0b7990a514634120b11155c8235063d803e00c6c5b8ccc9c8b997bcbbc7c4c38c8d3e3500c6c5b8,
  0xa4cc97929ebcbb474f201660d300babea3a19b9493a2929c9abb95caa74b4ecd0d474c1cd200bd93929abab6ce4e4e00b09e9794a8929d9bbb96caa95c5220d1,
  0xbb5f535d214616114fce00caa495ad929e9cbb97acbea3d1d2d311155e56270d49270095b69a9c92a29349ce4900bd96929dbab6cf5e5e00a19b94939acaa9cb,
  0x46521cce0094ba9a9b92a193969da8275146cecf2700cbcc939abca3caa496b0929e9dbb97124f11155ccf00979eb0a89d96a9a19bba94cba4caa3cc93929abc,
  0x27555bce270094ba9a9b92a193a7cba3cabbbc9c95cca2ac9d96a8ce535f2b4c59111d46ce00a2cc959cbccba3ac93a19aba94a8929d9bbb96caa72c4d59122b,
  0xc0c6c5b8ccc9c8b995bcbbc7c4c3340a275d362b116906808438016f1867327e7f336f00c6c5b8ccc9c8b996bcbbc7c4c3898a36360097ba9d9e92b0969cad95,
  0x7f336f00cbacbfa393a2929c9abc95cd2c0e4d890095bc9a9c92a293accba36f122c4d6f00929e9daccaa3a097b4b0b596b2b1b3c19f98a5af93a6a2b799cbc2,
  0x97cba4caa3c6c5b8ccc9c8b993bcbbc7c4c35d361611717219190093a19aba94a8929d9b96cba7caacc6c5b8ccc9c8b995bcbbc7c4c30a6f464e8953361d2b7e,
  0xb0b596b2b195af93a6a2b799cbc0c19fc2ae97c6c5b8ccc9c8b998bcbbc3b30a27346f554b19124d0b11151782068084673d012e8c8d8e8f39190096b0929e9d,
  0xb2b0bb99bea0274d0b28155882d0050500cba4a395ad929e9cbc97bfac160e5749286f00b09e9794a8929d9bbc96cba95d53213900ad9eba929c9aa3a4caa0b4,
  0x9a9b92a193959ca2a3bfba054b4e0e4d481d0500a29c9593a1929b9abc94bfaccba7bea36f4d480b28491d0d05050093a29abcbfaccaa4bd95929cbab697b496,
  0xc0c29f94aa93a5a1b7980519202435160b661702632600c6c5b8ccc9c8b994bcbbc7c4c37879261900b09e9794a8929d9bba960a195b515e39050500a7cb94bc,
  0x96b1a894aa93a5a1bb98bea3211d7c236c353a2075650d0d0098b7a1a593aa949fc1c0c2cbbb9a9b92a9caa4262125351520470b651801630100a9cba4bccac1,
  0x15011500a2929c9abfa394aaa1bca9a797b495afadbbcbb3caab98b593a6a5ba994b4e0e0d6619201c357b3b226c1500a797b495afadbccbabb5a6ba99b3caa9,
  0x97ba9c9e92adcba3bccac1c0c2a095af93a6a2b7990a15555b2c263105120b6a1707672700c6c5b8ccc9c8b995bcbbc7c4c37e7f3326000a3e01154ecd15000a,
  0x95afa2a096b2b1b7c29f94aaa1cbabb593a6a5ba99cac1c0c6c5b8ccc9c8b998bcbbc7c4c30a155b34552c054ecd0e6a07840266236c3f8e8f410e00ac9db096,
  0x19023024736c34225b7b200200959a9ca293a796b0929e9dba97caac0a4ecd4b0e1c190d5b362b0d0093a1929b9aba940a27460e0e009cadac979d9e92b0bfa3,
  0xe0a0201555b362b11264c0b69321806670100a29c9aa7bcc29fcbaec1c0b194aaa8b798b593a6a5ab96b0929e9dba97b495afadbb99caa90e050a4b0d261d76,
  0x9a9b92a193cba4bcc2a0cac1c097b496b2b0b7990a0146510e36110b3405168335073c800200ad96b09e9dba97accaa3929c9abbcbc2c0c1a095af93a6a2b799,
  0xba97caac0a0e01513602552b05260100a3969da894ba9ba1caaccbc2c0929c9abb95af93a6a2b799c1a00a0146510e36110b182b324c6967060500a39da894ba,
  0x190500ad979eb0969da8acc201a29cb79593a1929b9aba94cba7cac1c05b3450552b26324a02461d24190200caa3cbc2c011180b020094a89d9b9695ad929e9c,
  0xcac2cb3d3c35070094ba9a9b92a19395b79ca201c0c1caaccb969da8979eb0ad555b345002362c26314a0546060200c0c2cbc1ca17180b0600c0c2cbc1ca2425,
  0xbcbbc7c4c3075a3435567b08853b038e8f410b00adb09e97a89d9601a19bb79493a2929c9aba950207545a34510545064b0a0200c0c2cbc1ca3132260a00c0c1,
  0xc5b8ccc9c8b998bcbbc7c4c3075a340d743b3a8e8f410d00cbcaa92120190d00b79db001929e9c97b495afada0b596b2b1ba99cbb3ca029fc6c5b8ccc9c8b998,
  0x95ad929e9c97a0b596b2b1ba99cab3cb029fc6c5b8ccc9c8b998bcbbc7c4c3075a340b0d7c5709853a048e8f410b0097b79d9e92b00196b194aaa8bacbcab3c6,
  0xc6c5b8ccc9c8b998bcbbc7c4c38e8f411100cac1c0c6c5b8ccc9c8b999bcbbc7c4c3429091440e00b4af9995ad929e9cbc97cb02a07c57090d0001b09db7b4af,
  0xc2c096b2b198b593a6a5b799c1a3155908037d6986114340846b0f1500a0cb029f95afa2bccac1c096b2b198b593a6a5b799c2a309040e6a87113f846b101500,
  0x7464121200a89d9693a1929b9abc94cba35348121200b1aaba98cbab0193a19ab794a8929d9bbc96c2a3347405234553101600929ca0ca029fccbc95afa2bbcb,
  0x96b1aaa8ba980193a1929b9ab794340f7445051700a29c9aca02a0cc9995afbcbb9b01b0929e9db797c2a996b1a894aa93a5a1ba98150d594d087d16505a051f,
  0x18561c0b00a89b01b0929e9d97b596b2b1b799a9c2c1b3cc9894aabcbb505a841f1e3837771c00a002b1aaba9894a8929d9bbb96caab0834177452221800c1a3,
  0x96b79b9d92a801a7c2b3c1aecc9894aabcbb501a5a1f382d771200c0c2cb430e0e00b4bacbcc99afbcca02a093a29a95ad929e9cbb970b7a0d1512090e7d084c,
  0xabcb029f96b194aaa8ba98878808525f2204741c0001a1929b9ab593a6a5b799a7c1ae96b194aaa8bb98456b1a2d75150098b596b2b1b79912841200a9979eb0,
  0x15160d0099bbb1b296b5989f02caa0bc9d92cca3c2959a9ca293cb1d094d16105f080386160095af93a6a2bc99c2a3346a1c101d00b599b2a09bcc929dbcbbca,
  0x7653040a00a6a2b495afad9993a19a01b09eb797a7c1acba929d9b96b194aaa8bb98ca029f0a0b0d687a0607455a051a3429745275030b00c1ac0a0b0d0e1229,
  0xcaab0b2a340a765309041c7429171969220d00a6a2b495afad9993a19a01b09eb797a7c2acbab1aa9894a8929d9bbc96cb029f0b0a687a0607455a051b342a74,
  0x96b194aaa8ba98cbabc1ac929c9a95af93a6a2bb99ca02a00d0b2a340a74231c29174c69080d00c2929d9bbca0cb029f96b194aaa8ba98c1ac95af93a6a2bb99,
  0x3861500c2acc1a3929c9a95af93a6a2bb99ca02a00b2a120a290f4c6908120001a1929b9ab593a6a5b799a7c2ae96b194aaa8bc980a0e0b456b1b2e761200c2,
  0xb1b296b5aec2b3c1a9cc9894aabcbb0b0a0e0d842e501b5a371e771200c2accb02a0cc96929dbcbb0a0b342a0d121c15095f0d00a0ca029f98b596b2b1bb9908,
  0x9995ad929e9cbb97ca02a00a120b7b56080a009b9d92a80199b7b1b296b5c2a7c1aecc9894aabcbb0b0a0e0d842e501b1a2d770b00979eb09b9d92a801a799b7,
  0xa593aa940664120099baa5a693b598066c0d000a0606000a95b79a9c92a293014a0a0099bab0b296b497078107000b0707000a97b79c9e92ad9501540b00b4af,
  0x986d1b0099bbb0b296b497821a00abca22190016170f1600a30ac10f0f0098bba1a593aa9465170098bba8aa94b19675160096b79b9d92a8940150010098baa1,
  0xa40b0ac2141400bbbc9a9293cc4f1f00bbbc9e9297cc601d00a002ca0808009f02cb040400111c1c00c0c2cb401c000d12050116191a1b0f160099bba5a693b5,
  0xbc9c9e92ad95572200aecb30210099baa2a693af950668060099b7b1b296b598841d001634071d0f2015150097bb9d9e92b0965c20001611041b081d1f141d00,
  0xa30ac2100d0011060d150316060097bb9c9e92ad955616009f02ca030300aeca2f150016111c04151d0e0621221100222414220095bc9a9c92a2934d240097,
  0xc8c9cc62160006120501100f181a150005011015161f1c081000bbbca69399cc701c00abcb23160094bc9a9b92a193481500140d10100097bc9d9e92b0965d10,
  0x99bcb1b296b59887180099bca5a693b5986e1600c0c1ca3f0900a002cb0902001115030c150016180c0c0002c3c4c70c0c00bbbc92b8c5c6cc611800bbbc92b9,
  0xc8c9cc911100bbbc99b8c5c6cc900f0009120501061502200f0e19111c140900bbbcb49799cc8b110094bb9a9b92a193470e000615020e1109041d16180d0900,
  0x8020099bcb0b296b49783080009161c080c0e0419120400090c1008121b030a0006090900a40b0ac113090006150209080f11180600c3c4c7441800bbbc99b9,
  0x2040103010001090e010001091704000106040100a90bc11e040002120200010502000201010034070a0204140d
]
private def cert7 : Certificate := ⟨8, 8, 255, 63, 167, 68, [0x859842ac215410a5082c8416020a0104f, 0x9f184f8827bc13dd090c04858242a10b4, 0xb4505a2428c814630a2d8516827d813eb, 0xc16060903046172d0b9605c902e46168c, 0xd6b86b5834aa1a530d29063c431e0182d, 0xde306f14377a1bbc0d7286b9035b81adb, 0x104a88250405a202b1015076143b061d82, 0x12110908444ba225b112d08278413a2096, 0x17cc8be605f2e2f9412c8096384b1a2424, 0x18310c11060662fab17d50bea45f4c2fa5, 0x18bb8c440621e310e18858c19c60cc3065, 0x19440c84063fe319818cb8c65863263188, 0x1acf8d67069f434f91a7c0d3d4696e34b4, 0x1be00dd946e1437091b840dc146b4235a0, 0x1e788ecb873c839e31cf10e77c72563928, 0x201e9009080423eb91ecd0f6647b303cf4, 0x20b0902ac815440a920531010880824040, 0x241611b0c8d8044fc227c90e44859842c9, 0x69bdb4de9a6f2d37869bbb4dd9a6ea482f, 0x69c1b4e09a702d38069bfb4df9a6fad37c, 0x69c5b4e29a712d38869c3b4e19a70ad384, 0x69c9b4e49a722d39069c7b4e39a71ad38c, 0x69f934fc5a7e0d39869cbb4e59a72ad394, 0x6a0a35045a820d40f69fb34fd5a7e8d3f3, 0x6a0e3506da834d4196a0c3505da82cd415, 0x9f48cf9367c133de76a103507da83cd41d], c_7_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close7 : Refutes (746529, 642976, []) :=
  check_sound (c := cert7) (by decide +kernel)
private def c_8_0 : List Nat := [
  0x399d2c472bc1e6f77e3f5fcf67c3c9e84d279416e4d003f1fafe32978bc007a3c9faf87b3dde6f072b1dd2e6311917e5e00399d2c672bc1e6f7793d1faf67c3f1fc5f2f1717a5c,
  0x79bc1cac074b99dcce3fa00100800315c4de6338d88e06fb958ea757140a40062b89bcc671b11c0df7531de8e155ac8a45000399d2c572bc1e6f77e3f5fcf67c3c9e8572c969744f,
  0x291316a635f2fd564f04108e83a3a8501e7d04001bcdf70311a8d378319c6e57a3499ae160b4180ca643a98ae261b75b6e663be1b8b25594116bb0f814a86c4e9088400763adc8f7,
  0x318201e751d21538a30f9251208003f5e8f27cb39f6c46032dd4e70903cfa0f00379c4e979bdde2e07ab998ee475bb1e0e57936986db66329d0c57ebe1ecf9673ed88c065ba9ce4d,
  0x73bd1e4fd7c3d9eef37839586e9731356a4c272dc7c3f5211c92a607801bcf17db11c0e77cbd580cc653a1e4da62b89b6f073395e8d27ebe1ecc36eb05a8d07531c9aab2794898b5,
  0xd801c4fb63b81cef17cbd586db653a1e4ce6f3318af073395e8d77ebe1ecc26b30196c9753109aab27820c2b5261381e75051b8ee7c16050e408003d5c0c478be5f8da7db1dbaea,
  0x7b3d5eef37839582e9730944e9416001bcdb6eb898aea6fb818ee869b51c6c6793c5ecf57cbdde6f072b11ccda7e345f4c360b41d2e704135645c472ac9e9f261387c1b5b8fc388a,
  0x431a818703e8c40a8202801bcdb6eb898aea6fb8188c77434da8e363369f8d17d305a0e7793c5f2f67abdde6f072b0dd2e604135645c472ac9e9f1f870588a231214c3e003c9e2f9,
  0x6c305a6cf72b1812703e8b8068101801bee36f381d0db71315a2f66d375a8c76832990c36735992fb6230196ea73bd5b2f866b09b0c169b3dccc60d8209aab27a7c1eb22e238323c,
  0x6f381beea62b89b6c671b4dd0f779bc188e973369e4d16032990c36eb05a8d072b1c9aab5913cb8084fa381e1b1f0156e3a0b9a40685018019cd664bed88c065ba9cef16cbd19ac2,
  0x68be986c1683a5ce3f0e0b11408003e5b4f268b2990c36eb51a0d664bed80cb753d1b2ce6136182d367b958ce362381bee763bc59a0326930741734a1416723e8c01281580040a00,
  0x700400dd6a31d82d06532186ce64bed80cb7539de8d978b3588df61361ace56300c9a853482ce47d180052a01003f1b4f278be5ecf57bbcde0e561ba5cc3f0411890a604001b4fc,
  0x49890386c5a040c0653d2e03a010037dc0e3633c5e8f273be5eada7f3f5f8f779bc1cac474ba9ecd16eb518ec16830194c87330df0ce580140601128990e48530fc94b7360650c6a,
  0x7330df0ce0186478863503812007a375a8f278be5ecf5783b1d6e672b4582d065321d4c37d381cece77bf9fafc6237980cc65ba5dac762b89d0e47734806a90091c8c87110944e2c,
  0x3ba9c1605003d5ecf9733a588e5783cdee05042dc9c0100801a2f66d375a8c760b4194c87330df6c46032dd4e77ab38024d0c8f01286351f4180100345ecda6eb518ec16830194c8,
  0x702400c77436dbac37132d98c07db11bcea73bc5f2f67ab15e4d17e349eef37839582e97313402032f27c9e7b270655a562c015741711a5010006033196c571311c0de72b1de8ce,
  0x7130dbadb7431d80cc65bd5ecfb62b79d4e77cbc588f2693f1a2f779bc1cac174b98065e268053e4f3d8201258102b498055b878389400801c4e063b11bcc06632dccc57c3395078,
  0x79369c6e063b11bec26c359cac67a3649a032f0051c5c4c220b65d5e910103c530e95c951803000e869b5182ea71b818ec46fb09b0d673319f0d92680cbc014717130af4b0c81000,
  0x6d3d9eef37830dd2e679371c6e063b11bec26c359cac67a3649a032f005108e2e26018b3261396e081f9054c4057254600100341bae869b5182ea78be5eafc6e3d9eef37830dd2e6,
  0x541e012043d9c410834d0d06c994d8605a815d14408007c365fcfc7ebd1e4f779bc1cac274b9864381aa6c100063ba1bce0623898a015500c00dd68305a8d3743edd4e778be5eafc,
  0x6db99ca5e5513cf009099d8fc56112b1103b24a841000713818ecd6f33002c065b25d0fb7539de2f97b3d588d67a345f8d76136182d367b19eef3783958ae9733c9c25e5513cb853,
  0x2c27854090c0e50a695329416453b01000f779ba5e0ec75b9188e672bf9deee5bad8960900381c40165bd594fb60331d4e7793c5f2d262379bac16a341d0c77a369faf87b3c18ac3,
  0x6135996c974311c0df6338da6f97b389cef56ab45e2da6eb518ec168321eef374bc1d8eb72399caf4673f9deee61b6d80cc653a98a5e5513cb80457a5864834c2686c3138ac11a08,
  0xc801f8fd7f0e02e007b3e1fa37080018cea67b4d82d86120c1e0073ba9a6c1633ed200c003e1a21a0402c00f779ba5e0ec75b9182e672bf9deee4a24c480800379f0cf7db61b201,
  0x31dcad06a305bac34287400d97a0c038006c34d8cc167b0192c872b09e4cd40998041900311d0c965b01acc2009c42e000805c321b08001cce961395e0f37ba6c3600793d1fa35,
  0xc8703a1e1008c0424150380400673e01c0e00395ccc860305e06d1500186ea6432980d0609b0480066bc8040200369e83b11801cae66a3058ef04888000c772b4da8c171b19161e,
  0x7b3e1fa140a001f8fd7f0542a0078bc9f22512801a2f40c06000042f170160c078402e19010701c1d0f0904e0200371e440138018ee86835182dd61a2048007abd9f22707000b80f,
  0x80902e120a054462a1600800e674b0dcaf079bdd4c2c003f1fafe250a800da7c0f42a0062ba994cc6036d86760a0002a140909c2400733a580e5783cdee8013801e4f47e8482400,
  0x633ed341900010bc032797024140a8a8480c05864380f0600038290e87000d57a0a4520013094180c003c9e8fd13098002e150b05400793d1fa4717000085e0193cb8020c0301e25,
  0x62b95e0f37bae8640070bc8a2310035df82d16801c2f6298c000c672b59b0c26fb112a2e00319cccf69b05b0c2410b000f1793e46829003d5ecf91b07000d17c068340073ba9b0c2,
  0x69b5182e36323c08002e178064f0101018100905c040062ba996cc60379887b060018cea6b36184df62260080002178065c010302e1007864341c148b0362e180b4623201001cce9,
  0x63b99a0d460b75868616001eaf67c98c540078bc9f261140004c2a13001ecf87e9244c001306c101b003d9f0fd1406c00e77538d8cc77daf0320063ba9bee06238d8cb2060018eea,
  0x48b030210402400d27c084420063b99bce0623898aa8160018eea6db7586e262a8046000d8984828150543a00160541218118742a00160b43423048b000e57337586c77828c5a00,
  0x7c90c620070be4aa3000399d2c672bc1e6f75e8b400f57b3e4ba1d003c5e4f92d864005c0101018190e88c9e03140a8120b0c07c58020031dcade70311c4c5538b000d27a07c3e00,
  0x7432d98c06f31002791a8018ee56fb8188e3632b86800190d034320031dccd36a305c6c6460d000c77337dc0c471b195e32000080624278c0623218801ceea6db0d8afb510c800dc,
  0x339ec0d06801b2f2178ac00c672b3da6c16c309021400060682e1b08c285e02848062b0b81400d7790ac56002787c06351b0286c00673c8140a00315cacb66301bcc43b8d800c5,
  0x397818320689c14340f0600a0066bf00e070030dd0c865301a0c135820001b2e0c4bc0506014001b1897846020e864640505820281e1585c420d1701400c57332d98c06f310f02e,
  0x6300562010000c200400008060300319d0d66c309bec400a5c06002e0080a040797820030b93c60060901c040073ba998c062becfc0700335f2060300004190e8b4b81b028981024,
  0x8001ceea67b0584fb4203c00e77535182c77da48180063ba9a0d460b7586890380184ea6432580cf609a00c00009780a00623a992cb603598472010000401008018ee86fb8188e3,
  0x723add8f03f83000067fc000e0700345de16038000805008180e12130d4104f060941e0e080a0542003001ceea713158efb5c84000d27c8881e000080c08050603c200c00365f233,
  0x10000c09058603e36160240004018182402038301c0f0e040221a0380184e66432580cf6099c22006239992cb60359846f08001ceea64b0184fb3983c00f1793e4220e00395ccc0,
  0x1c0208068100004018a4060005810180f020001012060000e080582c00f57b3e4260b000200e070002c1808040000c1b0600012260580004051182400040093c6a120101c1a09,
  0x20040c020c00400010181402006239592cb60359846e0280006010201000c272b2192c067b04cc040001002080500400040300812150200004050380800c775379c0c4713155607,
  0x0
]
private def cert8 : Certificate := ⟨8, 9, 511, 63, 196, 84, [0x8528416020aa1054082904140209c104d, 0x85a842c0215e10ad0856042ac215210a8, 0x9f184f8427bc1221090e04860242c1212, 0xa2e8516c28b2145509f584fa027ce13e5, 0xb4805a302d1416860b408518c28c0145f, 0xc740639831ca182c0c12060882e4a1724, 0xd2f0696434aa1a530d27863b431d818e9, 0xddd86b9035c21ae00d6f06b7035b41ad9, 0xec28760c3afe1d7a0de286f0837821bbf, 0x101b080c4405a202b1013880883b1c1d89, 0x112e8896c44ae209a104c8825c412a2093, 0x12c2890b44850242412110907844cc2261, 0x17cc8be545f28259912ca096404b1c258a, 0x18320c18c60c4303617d58bea45f4e2fa6, 0x18ca0c64c6220310e18858c3b060ce3065, 0x1a538d258650a320d19010c660632e3196, 0x1acf8d6786b3a359c1ab00d3e869ec34f5, 0x1bb10dc286e1037071b830dc146bf035a1, 0x1cf20e78873c039df1c8d8e4286f7a37b2, 0x1ecd0f6607b2e3d961eca8f39076563a3f, 0x201f100f4802840031f5b0faac7be43de7, 0x20541029c814c409a2047901088080403f, 0x21c010af08556415e20ae9040c815640a9, 0x69ba9207c901c46b322aa9152889d8438e, 0x69beb4df1a6f6d37a69bcb4de1a6eed376, 0x69c2b4e11a706d38269c0b4e01a6fed37e, 0x69c6b4e31a716d38a69c4b4e21a70ed386, 0x69cab4e51a726d39269c8b4e41a71ed38e, 0x69fa34fcda7e4d3f169f834e61a72ed396, 0x6a0935045a820d40f6a06b5031a7ecd3f5, 0x6a0d35065a830d4176a0b35055a828d413, 0x9efd4f6d9a840d41f6a0f35075a838d41b], c_8_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close8 : Refutes (746529, 1820592, []) :=
  check_sound (c := cert8) (by decide +kernel)
private def c_9_0 : List Nat := [
  0x65b517ee36f37550c052ac55ece5516cc666349a81e681f24930461290cba0450908bca01911cc00f00375bce36a354341d3e1f400d668329b8d368b254ccd65b89b4d83e1f4367c,
  0x6029562af65aa9babf833b4b663492604a432e83402685084408442a990be3431801aed26637db6d963b0d90c5622b1c4d85e3694ebb582b99ea959359a0ab653558cdc69b4592cd,
  0x69b4592a766b2dbcba2d83ddb068398dfc121f400e468198360452108bd1c861103c00c76431588ac5e3694ebb5733dc6d56cb59a2d064aad94d45b2c9bcc6532d55ace54b0d60a8,
  0x84088a4010142e189587c361c6300389b4d86b34150ca6e34da2c953b3596de5d0845e8e4308844005dad984b95aab1b2a9583397ee36ab514cb452ab95acf71369b0d6682a194dc,
  0x5cae19eac6aafdb2a95db39acd165b5da4d064a9d98ca6fb75b6ed83bfa0106078487c723b0ce0463412110a30318014cb452ab95acf53b55b4b255b2152c56232958ed83bfa0102,
  0x6caa950c067328c698493b60efe803b9e1067283cfc0221974cce60b914e43b1ca30cc0053b7978d668b4192aa65b29aac6813cdea847b0993ef72119800b671b5150c25aaad90a6,
  0x213dcd0005ba9972b567b8daaa558abd54c75430980ce56351670676b960ee60b914e43b302200c600030d8ec5643117aab593194ebb52ac15ca95bb094cb95ab3d58e36ab51b4c1,
  0x63b0d56c862b1158d55929d76a5582b99ea96d2f1a0aa5430194c907bb60d07773f9caf08018d24983318204f37abd8d0e7743a5d4fd75bf0d4012e89514ec30001f2fb35001aac6,
  0x6429972b867ab0bc62733949c460c9c8661f2e98cec62003798cd560b59a2d064aad96ca6d2c8883850808c6006f2dcf8190c801acd065371a6d164aa99acb71369b09f501188c00,
  0x1d17c0852219f84a214588400c66d305acaa5430196ca218e5164300359a0ca6e34da2c955b3596e26d36142a22492400c057b0d62aa5a2b592a8612d57ed55d29d76a5582b952ab,
  0x2112892430032172ac53af54cb85a33956d45f1d4da271280184b5642e570ac6ab1982b157b7964a65a2955cad67aa588a75eaed56bc6d2e9acaa5430196ca07980c4723b1089244,
  0x5a2b94ea65aa955ead5438dbaab6431588cf563796caa61b59a2d064aa596ca6d2dcc00f310842e7c0cbbc9c530ebc5e4f41290d301449a7430f67ebddf8f87d06000d56338dbcdd,
  0x53af576cb55b797e431f0cd0099010e4a48e188e8fe3501001bade71b51aa482512486005b3544ae40909400a65aa955ead543557ede5b359a2d064aa596ca299f066144e89400d5,
  0x52ac15cd668b4192cb6538dbcdd53af576ab642a58ac4672b1a8be3003c308949094ec43011693a404025c4e1800351aad9672c9b4a65a2955cad67b59a2d064aa194e36eb0552c4,
  0x4909404005bb558cab6429972b864ab0c417211cc4200612e554c761b3d56c854b1588ac532d54aaf56b2550d560860c00f39085240272250a6380100150c2602a98ec3532e570cf,
  0x5b37958b85ca9990ab542b55ea55aa9d5cb45bb559ec06131d54c46283cc018011d93025449882eff2714ce67c80852069d8241404005430980aa63aa58ac367ab03060078084289,
  0x6532d50c968345accd69b71bade71b51aa3b1ea3d1c3c10801bade71b51aa452391830006c369c4cb66ab192d169b7194d06b375bce36a354964d51a90980f0032996a964b41a2d6,
  0x4e2346c270031586aa63b0980ce5638da8bf5dac15ca9532d54aaf56b3d50d55bb7978dc69b35acd1683254ecb65389b4d80c245103e108c8ba568105c8c26432105e2600361b4e2,
  0x3e074ea711b8d800d55baa180a558abd92aa723942e5e730d400b361ac180a558abd9eaa71b55a8d965369b0a962b8558a8613399ae25f8081eed8341dfc0780098ca611f085364c,
  0x56af988a75eaed9eab6f2d954c762b0d9cac6b345a0c954b2d94e36ab50040f1a938f8191b0a08c8122851229d1f0dc00a557ab592e36f37556c85c2a184a65cad59cac6a304a673,
  0x38da8d55b2a588bd5db3d56d965369b0e1562e59cb3712f94cb452ab95acd538081ee40d04902293c86cf60c16940180059b697ca75da9560ae652a404081496c5200532d14aae,
  0x103c18360402000af5f3117abb67aad50c25cad56cba68b4192a65a2b95aa76ab51c6de6eb6558c56735952a55832d94da598081e4e299f0501d409c4281e4e9447c104d99c1008,
  0x65b29b0ba0103c520c4d82c20a34d0a0b44e089c4a2321a0c51e8e43210400e00359a0ca6e34da2c952b3596e26d360d26b0703000aa67abd62a5602a160c3548dc1065308941000,
  0xd0014ab0572fdaad46b345a0c965b6552a75db3994e36f374b4331f08908821886800d959b15aabe5dac152b6612e56aac532d14aae56b39a8bf71b79baa86e34d9ad668b4192a7,
  0x56b394ee35d0081e1a328a5360c0584146282d13822712888c36005f2e980a558abd50c2532e56ac971b5556c8622a98ea962b0d9cac6a318040f0d0a03f092f1c214e41f25d2241,
  0x983800a75eae168ab532d54aaf56b3d54c75430980ce560081e0837038ac1b10a2030080030d62cf553658ab36f375acd16832d94d55f2ed60a964b516ca8612e56aac532d14aae,
  0xa80170b95633988c5642ad52c358ac154a65a2955cad67a9dc6b60103c4e0821a5cea65290542a00672cdbcb254b1588ab6429972b865ab1bab60103c4e0821a5cea0c058112c74,
  0x5aa955ead67aa1aaba7694c9c522b07c100055b2172b85531d84c0672b14cb552abd5acf540081e270410cea0e0a86110212b1f4040054b0d60a86029562af67aa81c27329842a1a,
  0x543096aab6429972b867ab1aac16f2c9da532b8201c723b0e00849070015cad52acda2c9642e596ac6aaf9bcb253af54cb85a33d56087695c9c0b3c1d050043703800c95a2b94ea6,
  0x5410d2e800b01074540b00190b95629d7aa65c2d196ab6eaf8e86c1585800b654b1586ce6a2dd4ab157aa98ea86130192ac6aacdc8117283d2216731790e070a8015ed152ab596c9,
  0x7132996a764b41a2d666b4db8dd6f38da8d5170c50c841786800b66a2a184b555b214cb95c33d587d073902215391d82c16003218aac54b114ebd5db3956b26f3054cb552abd5acb,
  0x2cb90225c40014867702801a8b65a2b95ac45eaad90a65cae18ec352ac560cf55369b00253aedc2ac54b159ccd712f8fa0e720442c520d200867607a4430651fa0d382d07001b0da,
  0x5cb3d66db5f29968a5572b598a7070141a5c09870fa963f82cf4091513c12006eb79c6d46a834200c06801b6dd56b516ca5582b952c453af576ce6fac9c0ab532e19ecc07070fa08,
  0x54b395cb052aed4e050697006ed8304406006eb7dbcc85cab1c0ab5c33db6b2692994aad663240a0e0e1f41809021d8ee150196006006fb3960b66eb218aa9622f576cb55b79c0ac,
  0xe00c346e291bc863002830087f09a5c1e2c3d00c00ad57295b6dd5a2e17aa76a2d9c0a65cb3d98ab642a58ac4672b1bebe3e80c346e21838386f293b60c15089e92e2c028016cd4,
  0x6033d5855109443404219d41e72448d40a00532e168a96229d7abb67aadaab6721b902120200170a5572b568db6f2c94ebd5db2dbab655b2152c562339bebe702b14cb967b30fa0e,
  0x563556ede63034a2550d0840aed838100e013922492172211802006700d68ae53a996aa557ab592a86a2e8aa5102938a61e028014eae5a2b55ea501aad90b86729972b55531d50c2,
  0x5cad59cac00aa180a558abd9eaa02068a2e483bfa0006388984261030014cb4568054ebb52ac15ccf54b556ce4291742404002d15ca701a955ead672cd64a65cad554c75430980cf,
  0x1bb4080053af56803543096ace532e570ab642a58ac467ab1aab672010346d218184271079d93012018014cb55680550c052ac55ecf55018ac611a81800a756ab968d45980d84a6,
  0x58000c180480186b000aa180a558abd9eaa71369b0026a8197ede0401d6cdc69b4592a966b2cca611f8cc289e030000e033e0200003008200e0001aa192ad57a956aa60214c0c00,
  0x1b45a6dc4f00800015b01c10de0a00c000101361b4e21f808000354b3d5cb052aed4e012e804000c5e01806d51200c000353b255aae52ad14c042700c000b0311818000301c0619,
  0x12015633986c554b1d54024880400025980c08dd0500800040281000035632d86c554b1d540b4800c00035532d60b152b0d520b32008000200b51aae31f004000265b3552c9
]
private def cert9 : Certificate := ⟨9, 9, 511, 63, 100, 69, [0x85584298214a1056082a0414420a0104b, 0x90e84864242c120d085a042bc215c10ac, 0xa2d8515828aa13ed09f384f9827bc13dd, 0xb9105c7c2e3c16910b4685a282d02145f, 0xc7186388305018240c0f85cb82e501724, 0xd2b0694c349418f10c77063ac31d218e8, 0xddc06edc35ca1ae00d6f86b5c35ac1a5a, 0x1019080ac40441d8a0ec1875e837821bbd, 0x120c8898844b62252104c882544120208f, 0x17cb8be585f26259512c70961448522422, 0x18190c0c45f562faa17d38be945f322f98, 0x18878c4306214306718330c18860c23041, 0x19028c80863f8319818ca0c64c63243110, 0x1acd8d58069f434f91a7b0d270692e3496, 0x1bd68dd886e1437091b830dc106b4235a0, 0x1cf18e78073be39101c850def86f7a37b5, 0x1ecc8f65079b23cd41e698e92c748439e4, 0x201f1002480063eb71ef50f79c7bc23d9a, 0x2055902a8814e40a620529023c80844041, 0x22709136c856242ab20af9055882a640fb, 0x69bc34ddda6ecd375240a120388d5046a2, 0x69c034dfda6fcd37d69be34deda6f4d379, 0x69c434e1da70cd38569c234e0da704d381, 0x69c834e3da71cd38d69c634e2da714d389, 0x69cc34e5da72cd39569ca34e4da724d391, 0x6a0634fd9a7ead3f469f9b4fc9a7e2d3f0, 0x6a0a3504da824d4116a083503da81cd40d, 0x6a0eb5071a834d4196a0c3505da82cd415, 0x9edf4f6f27b753db89edbb5081a83ed41e, 0x9eeecf76e7bb53dd99ee34f7167b873dc2, 0x9ef4cf7a27bcd3de49ef1cf7867bc13dde, 0x9effcf7f67bf93df19ef7cf7b67bd93dea, 0x9f314f9867c3b3e079f02cf80a7c033e00, 0x4f9c27cdd3e6b9f34cf99a7cc93e63], c_9_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close9 : Refutes (746529, 1816224, []) :=
  check_sound (c := cert9) (by decide +kernel)
private def c_10_0 : List Nat := [
  0x22801cae7761145c2e003b1c6e11690c5c0073389bedb6d3b5bcdd5bad8822d0037dc4e675bb1dae171b95ce2d158b9662b00395ceec2c158ac0076badd8e370b99c4df2c9598456,
  0x36a6404530036db4e67137ddade6eb0584542900192d263b418ce76a9a4c8361b001cae776148a0500038dc2ed763adcce26f940a6bc28001bee273385c6ec75bb5cae72f17cb8c4,
  0x30834d82a32a4dfe0f7e160000e7d83c000e6db69f20e00369b6f807001bee2733add8ed72b9dc2e3060381e8c06001a4c963341c6d76431d9ad4663858a64171413669168d8a449,
  0x2597c00d063b19a4c971b55ced7159a4c85319948965f2980192d2643518ee36aba98ce872b90182b348d85a6e800cc1a58360b0be006631da0e5723a9d0e1703258cce6932c188f,
  0x400018cd0638acc8365b2d800c96938daaea633a1cae416c00182b348ccbe58360b16c0070b81d0e572329b2c9643518ee36b0305a0b069fcdc3d2f97c00d864329b2c973b5cf483,
  0x6831994d8643518e2b320b9007a2814cde5300349c6d573b5994d964b95c8ea64381d0d165b1da0c666b5198e1628acd256320b88a8129ad8a433168fd000d361f8541e471813602,
  0x12801d6ec76b6db2e6653a1cae47532504595ea24ae0d4305c00e772bb1c6e16fb6db45e2e30c2c006fb89cce171bb1d6ed72b9c2c170aab02a006831990d463bb5a264388810000,
  0x61a456830702d0c5c2ba3d2c052f001ced67531dc8d51f9d8685c00039f40e00339cac56634196c969319c6d516c005c0c332500a90159a4b0332c001a4c66536592e7699a50625,
  0x119c4ee1b2e001b2ca633a992e870b819cd26634196e562830d2832f26c568678154b89647814b8006536592d26338da67f3288d36006cb298ce1703a992e872331a0ce6932dcac5,
  0x6ebb5d8eb6e364a8595f16400c96cb29daec75b71b0dd6bb9dac16411649ab92305c7e252c1702e006936592e872b91a0df6339dacd36a31d94d86438da20c34a0cbc5c06984d63f,
  0x470a000dc683c95a17003198ed1683b5a6de6b325b2dd6bb71ccca6db61d0e5723a99080171885220569e8503a410582e595f119723f44ae01a513f05800e76b0fc4a582e0fc00de,
  0x6bb1998d065ba990e46898ce0801718920150b2602e302b2c1e6187a3d5ec2819b046c752c17c0a4b3623cfc1c0b00190c766b5198e5629b934052c001c4c770b1598d0659d1ee02,
  0x3000838006a33596d06fb6db4e6663a98ce562a453880608d85a5f501b00a1c0707000d964b498ce36b381a6ea651fcca3d10a2838006a339bcdc69375c6d56fb6db4e663b958ae7,
  0x63b418ce162a0cd22e312402e3f1d30c463d471800428003259ceb65b35a8dc693b5bcdd68b8daae26631da0c670b142c5633a5810914e2005c17182c1e6290c3d1eaf60e0cdee9f,
  0x72b91c6d17531da0c674385c0160e0a05a08481c4d2b75a11036763002c6c006aba98ee870b8084323b26c16330034196cd6a331229c400b400d264b6594de6fb6db4d371b5998cb,
  0x69b7d941c140b506690b021209619adc6c441aa00ec3a5702c1a2511a20100064b199cd262ba98ecc6832dd0e572030c82b332501a053b240883a0034992c862bad96cc7337dc4d4,
  0xe85c00db6d399c4df76b79babb5e1382c0076b79ba53040b882170400190d86531da8c96c87106283894010782282000c664b65d6c566339a4cb73355d4c771341c2e074395c8e3,
  0x73b45c6d764b199cd265b858a534818810713207096160d924ca930105800d46431dc6d764b498ccc6832dcac529a40c4083894892160b998748f0287000d063321a8c773b44c871,
  0x550c438006332da0cc6cb29d0e070b958ac775325bece723542c8329a40c4083226c1c0f058080afd3b2194e1c1a05cb00f0036db4e67137ddade6ebf964b31487000d46431da0cc,
  0xe9dc4a0e2e2500a0f0036db4e67137ddade6eb0d885a0e801d4c97035598cb63b418ce16283c2c5348188101c3b218628e300081e0070ba18ac76831998ea67381aa150581cc0a1,
  0x6832c1e0806814ec442c23c2e0500315d4c772b91d0e17037d980f040381602029d888424f00800d463b1998d06cb25a6e368b29b0c86734996e562820e2642998920164183c461b,
  0x41914f00d4b0cc2c0b3b2186e0b00321a8c768319c6d1041c4c86d3006c2c006334192d963b51a6e368b29b0c8041c4a083229e0c8024d815e01c1186cee0d00315d4c774395c8cc,
  0x400192d9650150207000081805003258cce6932dc2e074315d4cc298201e0b2b19d2c15010142cf02101d420200319a0d46cb29b0c86734996e17031dd4c9743541e0838940c853,
  0x2413cfeba5a88488374a9cc08114f01000e772315d4ce030115404003b5bcdd78bb8140c00319a4c9653600ae16bb21a8c71599c8a9b3c020906d058018ed064b498ce16a988ce32,
  0x64b79dac56334196cd6a331bad175b5db8c833828126a48a70304d3d830000563341a2c871b5dc2ca6cb25b0ea6a34dcae4743559cd265b1c04e067b7d986d3006c162b33958c40c,
  0x6d399c4df75b540a02058acce56311fcb6c02bb058438060381c00643518ede62badbad76e3342a0d779c0024d232881c0071b9d8ae67137db6da76b79ba0e0181958ab0a03400d2,
  0x73b7dc4c776b140a0273338162b33958c46d3006d3a043c038aac02d9758888200196e740782418a8020018ed064b498ce56a988ce3507801a0c76334994c970b81d4d974395c8db,
  0x72b91d4d96434dce0262b39a4cb6fb35c0cf15988ce560581084323f9947878282756a4c27945807c108192aa30881000d264b418ce368b35a8cc6c321d4d970b81d0e572329d6d6,
  0x4c9b4060300329b2c96935dd4d874355c0d602b418cc86a31dc2d128158087f3282c98b55d0dc7662368681c006cba9a4e069b016221058018ed06ab258cd602b29b0cc6a35dc2e8,
  0x73338ac5519301625b2e8998888200196e740782418a80400196d066385aed96900994d864015c0d674345d4d42b01124500715490c05880cee081d8796a030033598c86a31dc6c5,
  0x6b3a1cae47337dd6d502809c4c702248ac03379e0107f32838780b2bb08700c3a00c00ca6cb25a4c670b4cfe651103800d56cba9a4e170395c8e869b29d6d673b7dc4c776b140a02,
  0x6a31da0c670355026707020ee47280696a601882c00d264b6594d363385ace06a81590c7683a1a2ea6a204ce0e02088c03c189bd5e500f2d4100065b4198d46c32194d964b498ce1,
  0xa0018cd264b6594057439004eb69b95ace67137d0267160301c271f31018006632d8ed06339d8a8f308181c0070b81d0e572399c4df150b1660c00321b0d769325b2ca02b85a2ea,
  0x83000d975349d0d3602c44c0b0032d98c669325b2ca02b21a8c775341d0e401395a6eb6b399c4df4099c08920402cde0c57850880e5b89080c404001d8e374385c0ea6810c84af,
  0x6932d9ce701315d6d374b65c0cf74395c8e67137c08920199d020805830a80e050251697548184eac5f844bac401801a4c66536592eb699a10427070019cdc02b25bc02628554c84,
  0x6932dcccd6a331d6d1029e1de8b048200c9705a91341f0782000d864329b2c972b5cf0812502c00de6ebb5bedb6d3999ce762834140945aa00c080034198c602b2992de6ebb5b6da,
  0x71b3c8a78408209a8c3c9f40c13242b0fe12060000ade6eb6592e701315dae16bb99c4df6536190e3679150278040291882428182648561dc240800321b0ca6fb6db4ed738098ace,
  0x73b3dbccc6a369beca6e3b5aeeb64b6590d865b40089201914f08104134180a04a1d169c080181ea41782d4a0300331a0cb792341e0002badb0c8738098aed70b5dcce26fb29b2c9,
  0x68bb58cd063b5190026eb79b0ca02b4992cc66b2d249d159400862339e014063818c400400355d6d6653659238202080c00643718cde688acf66a0c81000ce6d815aadd66b998a02,
  0x6e1c8180001375bced0502800080702c0006633418e053102000031701800020280c080400355b8c976b79bad063321a8c775b445c623795072840518ce01f020000403068100600,
  0x13b412090000dbade76904060002bbc16000201c0e00010340e000201c080065b499c074c01c00081581c005603810160a0603820040035406de1804000c902b71080e0031c0a06,
  0x5008000101804000107804000602004020062809bc01008000e040602c060903018000d070140c006881410eb0f814000663b5190053781400cb68331220e00331a8cd4e03400c5,
  0x18040a01000040404008018cd06398c08000080806030031da8c83800c0006
]
private def cert10 : Certificate := ⟨8, 9, 511, 63, 149, 57, [0x12ec897584baa25d312e9097444b9e25cc, 0x13b089adc4d6426ae135609aa04d4625db, 0x13ea09e4c4f1c278813bf89dc04ecc2763, 0x13f209f884fbe27de13ed89f684fb027d5, 0x140a8a04c5020280f14068a02c50122808, 0x14348a1a05070283314178a0b450522824, 0x143b0a1cc50e4287014378a1b850d8286b, 0x14458a21c510a288314408a20050fc2878, 0x14600a2fc517828ab14538a2945142289c, 0x147c8a3d451e028ca14638a318518828c2, 0x149b8a4cc5262292d14940a41051fe28fb, 0x67e88a57c52b4295614aa0a5405296293c, 0x67f333f959fc6cfe267eb33f559fa8cfd2, 0x6805b4029a010d007680033fd59fe4cfe7, 0x681eb40e9a05ad0296812b4089a03ed00c, 0x682bb4159a0a2d04968233410da07ed03e, 0x683bb41d1a0dad065682fb416da0b4d059, 0x6858342b9a15ad0ac684bb4219a104d07e, 0x6861b4309a182d0c0685fb42f9a164d0b1, 0x6882b4405a1fcd0e86873b4399a1c8d0e3, 0x68a2b44f9a276d1396894b4489a23ed109, 0x68f0346b9a34cd1a068b9b4589a292d148, 0x695fb4a41a4fed24a692134861a40ed1ee, 0x6983b4c19a5f2d2f7697234b4da59ed2c1, 0x69fd34fe5a7f0d3f7699fb4cb9a638d30b, 0x6a0135005a800d3ff69ff34ff5a7f8d3fb, 0x6a0535025a810d4076a0335015a808d403, 0x6a09b5049a822d4106a07b5035a818d40b, 0x6a0db5069a832d4186a0bb5059a82ad414, 0x9bd8cde8a6f3ed4206a0fb5079a83ad41c, 0x9f684fae27d6f3eb49f584fab67d5937b5, 0x9f6ecfb727db53ed99f6c4fb567da93ed3], c_10_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close10 : Refutes (483585, 1820592, []) :=
  check_sound (c := cert10) (by decide +kernel)
private def c_11_0 : List Nat := [
  0x41a0c00df71390603000309b229148014ea822a9c00df713908a4500339a0b066b51acdb542a000ce67ac19ad46ab694ea7002bda6bf60aad90ad3f9fc00b069b2192ad662bd2e97,
  0x753c400ae66acd6aa9622b0b45a003c1e506002ad9ab1592a570aa2311800ad66ac968a95faac9e4f000a55082540019ccf55b35a8d56d2090400148c106a800339a0ab66b51acdb,
  0x4c9480706002b5a4b25a2a57eab2914800d269b215aaf73a6532005d360201000120de03378016cdd0180c00af692e178aa60aacde6f002ada4b1592a570aa241200106743a5e25a,
  0x1f0015cd25a2d552c756998cc0066b4582ab57b5d008000309c42d168016cdc0100800dc6eb941c0e0033da2ab66b55aee04221000cd68ac952ab6b95cae006e375ca2f17800de10,
  0x40012e7f53aa0524f233cde3061795d080e010b501070812c401e4520000ce67b1958b06d22914005f3743c1e002f9c2201000158d258acd52b95512c96004c9987d0700329b03e,
  0x361b000ce67aa59ad46ab68d66b0025cfea7540a500f0810220c6717895082d13a744e006733d96ae583693a9d00301c4271380180de1289400ae69ad16aa963ab4ce67002ddb208,
  0x66b51acdb5027400ce67ab99ad46ab693e86002b1a6b159aa572aa2613000be6f07c3e005833988c65632d5c8640000d60836000d66c079ac00df713901e0f00339a0a966b51acdb,
  0x1bc20523f00cde0057b497ec155b215a7e3f001d0110880174d90884400973fa9c52a8139b0ce254007c98420abc08c27002edb2150a8010c9d2110800df71390844200339a0ae,
  0xd06800ce682a99ad46b36cf87c003399eaa66b51aada3d9ec00a7139189e11799bce0f1540bd085716838fc4b1007914860004028663f00176d80a05000af69ae178aa60aace070,
  0x3e2487a3d0037dc4e41e8f400ce682b59ad46b36d3892003399ead66b51aada4d9f000b06731d92ad65ab9247b002e9bc130980158cd58acd52b95512894003d9f0341a0037dc4e4,
  0x72864320061360502800335a2b154aa9ae4e27001a4d360aad5ee740a04007c0b170cc310b00186d8188c400ae692cd6aa9622b0b85c002edba160b000904b0d9f000be6c06c3600,
  0x1108800c36f0cc66005834d78bd553315e7839800221a0985cf628002edbc170b8014e27430a4e0110d128267b1e858060e40938501b0c9cc2c005834972bd55319587339801b8dd,
  0x3d9c052a82787c645e0b0019ace59aa558d42f17800110d12826321e9ec00c36c8c864005734d66b554b11585d2e80050733829cf0a83c0004a803d908662226045e0463c00180d9,
  0x78220f616002c1a6c4632b196ae44220002753859e10204044e04c540c83e78430ec2c006fb89c83b1d8019cd056335a8d66da3d0c006733d58cd6a355b48e3c0014e270b1b0f05d,
  0x231ec2c880b89d1c7c0c93804094780800d169b315eb07328d1e005bb70120900058060a3223800d269b315eb073a90c8005bb74140a002b99cb45aaa58ead3209c00270b1cc2228,
  0x7c80852193609cba170100094460482c060a0706c9c190c80160d25e2f554cc579dc360005964360b00349a6b354ab1ce622c801a4d3592a556e72c82c00b76f02c120008868264a,
  0x5833588c65632d5c8515800d61b1599c44172386c00cd672d552ae6a1a08e0066b3964a955b50a82b002ad9cb1592a570aa2386c00c26f0ac32000b044f6f20d11894f509bdc7af8,
  0x66ae57aaa632b0e4590019c98220e0aca8005f364381c001ac124e0020906300d8002c024b9fc32a80d824ce47110548c02000ac8eea213a42e1a2380160cd63b255acb572448e00,
  0x54afd565015800047039858321b54138981c15888b2e837884c403051a0d4100180160d2643255acc57a58d4006934d78aa57b9cf26800349a6b554ab9ce6a3100180d81088400b0,
  0x3382080005834d8ec956b2d5c941580004030a9082c006537880030005804f08180c22973f8655002001cce0195400c0016011cce0195406c9c4c2a070062b2f0cc040056b3964b4,
  0x28058227b790688c4a2ebd426177b8f484f81fbe5f6fa0b00194d91f8fc004028008a6670185884461105800ad69ac968a95faaca65300008086b280016cde0201000f0818442c2b,
  0x2c864de2a2d978205000349a6bd552c1ce7a2f001a4d364ab560e74d16c00c26e8a854005733966b554b11585b2c800f0861d92400c56f0dc6e0055b4d62b254ae15449200000440,
  0x28409e01601100ce1b01a00b26c378a8b65e0805801030414c32a8360018ad91b0d80050818589862041a000b069ae57aaa632b0e862000580450261006e490e1189e1b1919c0680,
  0x8016cd9008040002018102c370037dc4e42185800ce682bd9ad46b36d4c04003399eaf66b51aada5280c000228408d037248c80602001420704010dc6d050b01010591580c0600,
  0x2d9c807038019ad059aa558d63010c00c5710e4720066b3d66a956354be16000100c0c030019ccf662bd60da5083000b6710180c005bb8818040040c10970080c00020080c0816,
  0x2a91400ce6831958b06da2c5c0017034720d00335a0b254aadac561c8016ee40683400c2720b85c000100cd6371b1687e2b048182c391d8308645039400e006734198af5836d4450,
  0xd8000e53338ed2e371b0fc925a7887de0f40dbd80e000399ca63b0caa036541111c760053aa03e25400ec00033581d2e7f04a9c52a80687c5c3b450105a45038019acf592a556d5,
  0x68aa59ad56bb80da53002c19cc864ab598af4a91c00b0672f17aaa662bcec3b0006c0637038acc43f78909e6170d0ac00021b81c9853338fc84250b86c360057b3970bc55305566e,
  0x5721ca40061384582c00301c226130008c4a3e048a4661093400f12d151e646269f030123306000ba6e84824005db843018003359eb154aa9aa4d268019acf5aaa55cd53495000cf,
  0x338882a460d80004370d80cd62b048ec8e0629838304d741f8904b108c42c20130b0060056b3d64b454afd56511600186e11a09800661f084d445130b040521080160cf6231958cb,
  0x339a0cb572c1b69e2880194e32090400c06e08c46005734568b554b1d5a651e000904b1787862843c0805e0068b4d90ad57b99303400371bae51e0ac000914a9c1200019fc0e4c,
  0x4c8140a0001a5cfe4e53aa056990292096660f091002400301ba2412000046b27038a604028300a005b3840a05000080697271fcd609069409ea75411c563417838ae3c11904a22b,
  0x233d452f77cbe00a005733568b554b1d5a63048000a033fa5e06085419c4a4203800069703815e10304130ce150280004034b86c9c051d8140002019fd2e4e3591c124627890247e,
  0x2d025e63202989101a0b9080a0001024b4f179919eaf77c3e45205381009c6b1d91c0c530c0380a0001808b409193c5e61a0991c9c5d0b9080a000181406004b9fc0af10396812f3,
  0x80824240a1505502181f17012006e375ca3a0c001a2d3632b160e64605400dc6eb948812001901212048018ad81a84800d269b1958b073a34120057b397ec155b215a7d0380006f1,
  0x583498ec956b2d5c930c0000602311cc6e36248cc0e1f23978242a0a801a4d35c2a956e738848000201814227b7911894f50d221ee131105c50f8038f44ef97d3ec7efc7ebf9ff00,
  0x6934d72aa5639cea1500315be380a0001204169140800018c86649080000403049389840190649207198280003010141273310dc6c49250cdd0072387c806b0a9f82014050601200,
  0x813012a714810180d282a0300f1c90c601442228361d078017cdc0e87400cf68ab19ad56bb81201b00009d00a238409809538a4080c06941506b0294c2c0e0a1f85c15240783000,
  0x10098580400009d00a23840986b04a9c76e9028a5500d0203dd6ec76bb818142b838fc15240780800778744a230a05000d169b1158ae73224280001030a02e450501800013a01447,
  0x73160140068b4d66a956398c206000240a04231280c29110714e5d270100002020240a4038138d6061d91ca64d07018000204815d00a23840986b021c06e0629838fc120a8846216,
  0x30108070008040006018440c00023c00c000240c0a000100c0a0902044f6f223129ea1a7b84df007238f49c197cbe8ba0b7dbf02efd13bf81cff0302a001d8081000d169ac952ab,
  0xc04040087c0200028080e020001012100280006042480c00040480c6403000100c62020000805030041202042a098190811c0800024081200
]
private def cert11 : Certificate := ⟨9, 9, 511, 63, 284, 39, [0x8530415c20a8105308280413c209c104b, 0x9ee84868242a10b20857842ac215410a9, 0xa2f0516c28b414560a2a84f8c27c413de, 0xb9385c902e4617220b8f85c782d1c1689, 0xc71060a0304e18240c1186088303e181e, 0xd2b8694831de18ec0c75863a031ce18e3, 0xddf06ef437701bb70d6f86b7035ae1ad6, 0x104a88240411e202f10150761c3b041bc1, 0x17cc0be505f26259212c68909844be209a, 0x18310c1846066303117d58bea85f4a2f99, 0x18770c37861ba30dc186d8c19c60cc3063, 0x18bb0c5d462e8311018878c42c621430ef, 0x193a0c660632e319618c98c64863103187, 0x1a7d0d3e469ea349c1a4b8d25865103275, 0x1b850dc246e0a35fc1ad08d6806b363563, 0x1d8e8e79073c639df1c858e4286f803765, 0x1ecd0f6587b2a3d941e6c8f35079a63b2e, 0x20049001080063eb91f5c0fab07d563df4, 0x2082902ac815440a6202110104807a403c, 0x226e1136c87084383215610aac82c24106, 0x2407920388d4646a222ac1155c8a96454a, 0x69be34deda6f4d37969bc34ddda6ecd375, 0x69c234e0da704d38169c034dfda6fcd37d, 0x69c634e2da714d38969c434e1da70cd385, 0x69ca34e4da724d39169c834e3da71cd38d, 0x69f9b4fc9a7e2d3f069cc34e5da72cd395, 0x6a083503da81cd40d6a0634fd9a7ead3f4, 0x6a0c3505da82cd4156a0a3504da824d411, 0x9ed135081a83ed41e6a0eb506da834d419, 0x9ee24f6c67b5f3dac9ed4cf69a7b4b3da3, 0x9ee74f72e7b953dc99ee44f71e7b8d3dc5, 0x9ef04f7767bb53dd79eea4f74e7ba33dd0, 0x13e4f9f26cf9327c113de2], c_11_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close11 : Refutes (746529, 515744, []) :=
  check_sound (c := cert11) (by decide +kernel)
private def c_12_0 : List Nat := [
  0x2224884a00bfd0b2cbc9d7e1e5b4e4b6c3d6d5dcc1e0dfe6e3e2ddd9d8d2b0d4d37d91f64a20a8871a222488f700dedad8d2d3e4b6b4d0d6d5e6dcdba9a748f6,
  0xdbc0e7111100d3d4b5d2d8d9dde2e3e6dbdcdfe04d4c4fab4c00c9bbbfafb9b7d7b2e1e5b4e4b6c3d6d5dcc1e0dfe6e3e2ddd9d8d2b0d4d36b5df64a20a8871a,
  0xbbd4dedad8d2afd5d3e5e3e1ea542aae0973760f4f00cde4d6e5dedad8d2afd5bce0bdb4d0b3ceccb5d1b0c3c2d3b6dfc04c819daa1105ea760309957f134d00,
  0x7300b2cbb0c3bfd6b695117cf600e0bdb2c9b9b3ccafbbbad3b4dfc89509686d349500b2cbc9b4d0b3ceccd3b6dfc88e95349500b0beb8b7b1dcc7b6e0bdddb4,
  0xdad8d5ddb6b4d0d3dcbde3c7d9b1afb8d4d24ff6989d19447c7309aea5072a0b2d664f00afbbb9e3bddfb4d0b2cbc9b6ddd9d8d2b5d4d3e2ca73680b3a8fab3c,
  0xb0afb7d4d2e3bd819daa95114690ea1e805f0b4600b2cbc9b4d0b3ceccd6b69098956600ddd9d8d2b4d4d3a84f4f00ccb5d1b3cecdc1dbcfb2cbb0c3bfd6e0de,
  0xbd688e096600cfe1e2c1e4b6b0c3d6d54f664647731d1e874600d1c3b6b1c6b0c2bed4b5e3c780782d7300b3cecde4d5e1cfb4d0b2cbc9d6e2c1b5d1c3c2b6d9,
  0x78984744ab833a7c3a00e2dbc1d9b5b0c2d4d21e19838300c3bfb4d0b2cbc9d6b6c1e2dbcfd9b5b0c2d4d295f67c901e4744837800afbbb9b4d0b2cbc9d3b6e0,
  0xb3d1b5c2c3b0b1d3b7b8afbeb4babbccc7e0bdd5d2d8daded04f46a6a9092c3a6d55819d133a00b4d0b3cecce2dbcfddd9d8d2b5d4d3dfcab2cbb0c3bfd6b666,
  0xf74a222200d5d6ceb3b6e4c0e5c3b0bfcbb2b5d7c5c6b1cdbec24d3a7a8b217c879518a32200d3d4b0d2d8d9dddbdce6e2e3dfe0222421882100c0dfb6d6cdce,
  0xe5c0e4b6b3ced6d518a33a4000d3d4b3d2d8d9dde2e3e6dbdcdfe0414043a43a00c9bbbfafb9b7d7b2e6e0dfb4d0e4b6b0c3d6d5e5c1226b5d4921a787202400,
  0xe2caafb9b7b2cbb0c3bfd4b6e3bd733c5b7b0b4000d5e4d6c2d1e5e1b3cdb1c6c5d7b5e2caafb9b7b2cbb0c3bfd4b6e3bd814c877c23408b733c5b7b0b2300,
  0xbfc3b0cab2cbc9d4e1c1e2cfe4b6b4d0d6d57c814c237a40873c418f1d47a74300bde3c7b2c9bbb9b1c5afbab8d4c1e1c0b4d0b3ceccd5b60b2d69621d159741,
  0xc8e1c0e4b6b3ced6d57c81874c237a4043440b2d41623615a32300b5d1cdc0cce4b3ced6d5e1c1e2c8b4d0b2cbc9d4b69c1597a31d368f4400d7bec6b1c2d1b5,
  0xdcc7b5d1b3cecdd2b62c9811ea595432382a9a2d00c1dfcfb1c6beb5d1b0c3c2d3b6e0c71b45777f2c2c00b2cbbfd1c3c6b0c2bed7b5bde3c7b1c5afbab8d4e2,
  0xe1c0afb9b7b2cbb0c3bfd4b6e3bd232d9d11ea5954322a86a23836155b7b0b0b00afbad9b6b3ced4d2e3bd71a10b3800b4d0ccd6bfb9b2b0beafb8b7b1c8dbca,
  0xb00b4d0b2cbc9dfc1b5d1b3cecdd6beb8b1b0afb7dcc7e0bddedad8d2b6d5d3230b901b2c9d11ea545e2a09ae0b00b5d1cdd6beb8b1dbdcc7dab3ced5d2e2c8,
  0xdfe0e6d7c9cbb2bf22240b7d91214987a7200b00b1c6bed7e4d6e5dedad8d2afd5bde0bcb0c3c2b5d1b3cecdd3b6dfc023210b7a4c9daa1105ea7609037f9b13,
  0xcfb4d0b2cbc9d4b63c478f2300b2cbc9b5d1cdd7b4d0b3ceccd6b6919e3a98132200d3d4b4d2d8d9dde2e3e6dbdcdfe049484ba81300c1e5d5d6d0b4b6e4c3b0,
  0xb0beb7b1c5afbab8d5b3e1c0524c136b0c23809c178b2e5663151700c3d1cecdd4b6c0e3e1c6b0c2bed7b5b1c5afbab8d5b3e5c752809c17427a632e1700cae2,
  0xd4b6e5bdc9bbb4b0bfafb9b7d7b2e3c152809c368f150c6b5d1f2300b0beb7b1c5afbab8d5b3e1c05663151500e3b2c9bbb9b4bdc3c2d1ced4b6cdc6d7b5e5c7,
  0xe6e0dfdedad8d2afd5d30b7c814c225217983a8b2e233c7b8f1f0c561d740d0e761700c9bbb4b0bfafb9b7d7b2e3c16b5d1f1f00e1c3c2b5d1b3cecde2c8d0cb,
  0xdedad8d2d3e1c1e6e0dfe4b4afbbd6d51e9811ea60761d0e741d00d1c2e3ceccb3cdc6c5d7b5c7e2cac3bfd0b2cbc9d4b6e5bdb0beb8b7b1e1c1e4b4bbd6dcdb,
  0xd8d2afd5d321989d4c7a2ca8a51909ea761600bde1e3b4d0ccd4e2c0d1b3cecdd6b6e5c7b1c6b0c2bed7b5520c211d9616159d2e4c7a1500e2d0b3ceccb6b0b7,
  0xcce2c8d9b0b2cbc9d6dedad8d2afd5dfc1e0bdddb6b4d0d4d37b96161136ea8890761b09a50900ccd1b3cecdd6b1c6b0c2bed7b5d9ddb6b4d0d4dbc1e0bddeda,
  0xc3b0e1e3e5bdd7bfcbb2b7b9af0b17215d7d0c521580090411989d470400d1b8b6c3d9afb7d4d2dcc7e3bcb1c6b0c2bed7b580ea54855f2a047a0400bfc3b3ce,
  0x5c91136ee71a32670c00d3d4afd2d8d9dde2e3e6dfe0dbdc0d0e10750b00d3d4b6d2d8d9dde2e3e6dfe0dbdc505153ad0900cfe2b6d6cdceb3d1b5ccd0b4d4c2,
  0xdfc703f58c2b0d00d6b6d7c3cbbfb9b2b0beafb8b7d2b1dbc404097d215c570c5954250c00baccb3d0d6b7b6d7bfc3b0cbdcc1dbc8b2c9afbbb9d2b404097d21,
  0xced1b5d6b6d7bfc3cbb0beb7b1c5bab8b3e0c1dfc8b2c9afbbb9d3b404097d210b5791136e3a9e0c01ec29edf0f2f30d5c55611c34680e00e0bcd8b5b1c6d3d2,
  0xbeb8b1d6b5d1b3cecdd7b6dcbcdbc7dfc4c9bbb4b0bfafb9b7d3b2e0c1040991137d210b6e575c3a9e0ceced0129f0f2f30d0e27685a1c0c00c7dbbcdcccd0cd,
  0x5e1c146d0e00b7b8afd6bec6b1bfcbb2d7bddfbcb3cecdb5d1b0c3c2d3b6e0c004097d21794c9e5708029b7f140e00dcc0e7120d00dbbdec060600c3cbd0ccba,
  0xd3d4b1d2d8d9dde2e3e6dfe0dbdc2f30318d1000c9d0bfc3cbb2b8b1c6c2bed6b5d1cecdd7b6d8b0b7d2c1e0c0b3ccafbbbad3b404097d21915779064c9e0d0e,
  0x652f318d0600bfc3c9cbb2d0e6e0dfc5d7b3ccbbbad6b4dedad5e1bdddd9d8b6d4d3b0beafb8b7d2b1dbc70c040991137d302b653a6e0676750a0dad54290600,
  0xc3c2d2b60c040991137d0610653a0d6eea0854f529f4ee7ef1ef0600b6bfc3cbb2b0beb7e0c0c5afbab8d7b3dcdbe6e3e2ddd9d8d2b1d4d30c04097d06556114,
  0xafb8b7b1dbc7dab0c3d2c1e5c0b4d0b3ceccd5b604097d910c0e1006650dea5429862018970400bfc9cbb2d0c5d7b3ccbbbad6b4dfbdbeafb8b7b1dbc7b5d1b0,
  0xb8d7b3210a5c650b0a00bfb9b2b0b7dc04c8e0c0d8b3afbad3d20dea595e3314700a00dcdbe0dfe6e3e204ddd9d8d2b2d4d33d3e3f930600bfb2cbc9c5bad7be,
  0xebec011119e807e9990e059fac373b94070006b2b9e4b3afbad6d5e504c86c72370e00dedad5ddd9d8d2afd4d3e5e3e176750f0c0006b0bfb9b7d6b2b1c5afba,
  0x19e89de9096799010eac050100d3d5b2d2d8dadeca04e0c8e5b5d6cdb3e4bcb6d7ccced0b4bddcc1dbb9bbafc906b7bfb0b1b8bec2c60a7a584c0b5c6a130cea,
  0xb5d2d8daded4d9ddca04dcb2b7b9afbfb001ea5939abac4e0100b7bfb006dbc1d1cdd6b2c9afbbb9b4d0b3ceccd7b6dcdedad8d2b5d5d3e5bc4c0b6a135ce711,
  0xdc04c8e0c0d8b6b3ced3d21007015865210d7c5cea54290859843314a0030006bfafb9b7d6b2b1c6b0c2bed7b5070b5c217a010100bce003010100e1e3e5d3d5,
  0xb5d1b3cecdd3b6e0c07c79090802829e7f9b14080006b2c9b903b1c5b8d6b3ccafbbbad7b46a64133a6f0500c5bad7cb06d6beb8b1dbc7dfbdbfafb9b7b2b0c3,
  0xb3cdb1c6c5d3b508217a820990136f3a8a022c0ae71933923528890200beb8b1b0bfafb9b7d2b2dc04c4ea5459260a0006b2cbbf03b1c6bed6bddfbcd7b0c3c2,
  0x7c90192c926d350200ccafbbbab5d1b3cecdd706b4d0b2cbc9d6b66f9e1309900800bed1b0c3c206d0cbb6ccafbbbad703d6dfbcdbc1dcd8b4b2c9d2c8e004c4,
  0xb1b5d6bec2b0c603cd024c8a793a11650a0200c804e0b4d3babbafccb3d2c9b2d8c1dbb6d6cbd006bfc3b0d7c2d1b5c5c6b1cd03dc02070ae7083a0d338a8209,
  0x5010211010004b3d6b8baafc5b103640200010a01000201010004b1d6b7b8afbeb003570500020b040005020200b3d7b8baafc5
]
private def cert12 : Certificate := ⟨8, 8, 255, 63, 97, 70, [0x85504298214a1057082a04140209e104b, 0x90e84868242e120d0859042bc215810ab, 0x9f504f9c27cc13e409f184f8827bc13dd, 0xa310517c28bc145c0a2d8516828ac1455, 0xb9205c8c2e3e171e0b4885a382d161681, 0xd2a0692831de18ec0c740639c31c618e2, 0xddb86b8c35be1adc0d6d86b5c35ac1a5a, 0x1011076283b081d7a0de006ef437781bb8, 0x112908260412c20941047880c8405e202c, 0x12c2890a4484c2423120c8898844be225c, 0x17cc8be605f2c2f9417c9896544b24258f, 0x18190c0c460602fab17d50be9c5f4c2fa5, 0x18858c42861b8306718330c19060c63062, 0x18fe0c660632e319318c20c440621e310c, 0x1a7b0d3d4692e349619420c9e8641831fd, 0x1b830dc146e0835a11ad00d67469f434f9, 0x1c850def06f5c37ad1bd60dd486e143709, 0x1ecc8f6587b2a3cd31d8d0e79073c639df, 0x2020900fc807c403d20021000c7bc23d9a, 0x20a690408815640aa205390298814a4042, 0x226d90e3487084383215590574829e414e, 0x69bb34dd4901e480e235191a888aa844dc, 0x69bf34df5a6f8d37b69bd34de5a6f0d377, 0x69c334e15a708d38369c134e05a700d37f, 0x69c7b4e39a71ad38b69c534e25a710d387, 0x69cbb4e59a72ad39469c9b4e49a722d390, 0x6a0634fd9a7ead3f369f934fc5a7e0d398, 0x6a0b35055a826d4126a08b5041a81cd40d, 0x9edc4f6dda840d41d6a0e35069a832d417, 0x9f334f9967cc73e629f30cf8767bb33dba, 0x13e6d9f364f9ae7cd33e68], c_12_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close12 : Refutes (746529, 1547936, []) :=
  check_sound (c := cert12) (by decide +kernel)
private def c_13_0 : List Nat := [
  0x176087995131e00d1d0d6d4d3d5d2cfc6a4cac73b3c901d00c7caa2c6cfd2d5d3d4d6d0d1d7d81f1d1e800f00c7caa1c6cfd2d5d6d7d8d3d4d0d10e0f106f0e,
  0x4800c7caa6c6cfd2d5d6d7d8d3d4d0d14748499e4700a9cab3d8d7d6bca1adabc9a6a3b9b0aea4beb1c8d0afa2b5b4a7c4a5c1c0c6a8d1b20e59641c1f63711d,
  0xd0afc3c1bcabc9bba4beb5b1c8a8a5bfa1adaca6d8d7d6d2a7a2b4cac61e0e3f13820179089247633d36766b1f487e1f00a7c4c0a6c3a5c1bfc8a8d7c2979245,
  0x195084076473d631e00a6c3a5c1bfc8a892493f4000d1d0d6d4d3d5d2cfc6a5cac73f409d3f00a4bebca6c3a5c1bfc8a8d7bb8a92354900d1b2c0a3b9b7aec4,
  0xbca1adabc9a64076473d634000a2b5b4a7c4a5c1c0c7a8d4b27a96151f00b0b4b9a3aea7c4a5c1c0c6d0afbea2b5b1c8a8d8d7d6a4bca1adabc9a60f710e1e1f,
  0xd6d7d8413f1e00a7b0b4b9a3d5d2cfc6c7aed3afbeb5c8a8a2b1a9caa4bca1adabc9a6d8b30f710e1e6f031f0a76401d5964631c0300bea2b5b1c8a8d8d7d6a4,
  0xaca1aaa9c9a3b9b0c8aed7afa5c1c0a7c4a2b5b4caa8d8b20e5e530f7103051f0c997d174000bea2b5b1c3a5c1bfc8a8a4bca1adabc9a61e7640921d47631f00,
  0xa8d0b202097995121400afd4aea2b5b4a7c4a5c1c0c7a8d3b20b047a96140b00c3a5c1bfbea2b5b1c9a8a4bca1adabc8a6937747621d3d00d6d7d81d3d1d00b7,
  0xaaa1a5c8acb740525d0f1e53723d0b1400afd8aec7caa1c6cfd2d50b146f060d410b00a5c1c0a7c4a2b5b4caa8d7b2997d164100aed1afa2b5b4a7c4a5c1c0c6,
  0x4a977b1e0b5e0b00d6d7d8414f4a00d1d0d6d4d3d5d2cfc6a8cac74d4ea04100d6d7d84c404000d1d0d6d4d3d5d2cfc6a7cac74a4b9f4000a7c9b0b4a2b9a3a9,
  0x54171500bad3afb7aca5a2b0a1aaa9c7a3d4b22a0a5c51150a00a5bfaca2b1a9c8a4bca1adabc9a66957471d634b00c1c0a7c4a2b5b4c8a8a3b7a1acaac9a540,
  0xc8a8145e531e0f974b0a1300b2d1a3c6a9aaa1b0a2a5acb7bad0afc7caa8cfd2d50a4ca008285b50130a00afd7ba0c2c154c00b7aca5a2b0a1aaa9caa3d8b25f,
  0xa1aaa9caa3d8ae7354064e00d7b3a4beb1a7c4a2b5b4caa8d8bd4c1b787d3a4d00a4bebca6c3a5c1bfcaa8d8bb8c94364c00b7aca2b0a1aaa9c9a3a7c4a5c1c0,
  0xb3a4bca1adabc6a65b503318605100d2a3b9cabad0b8a7c4a5c1c0a6c3a4bebcc6a8d1bb8728249589334f00aed8bda4bca1adabcaa6063a640600b9b4a7a2b0,
  0xa7c4c1c0a5bfacc3bec9a8a2b1a9c8bad7b3aed1bda4bca1adabc6a6d0b80e401e9769478b1d574d2c4e1b064f02375160240600b7aca5a2b0aaa9a3d1bbd0,
  0x6904446861340400bad0b6a7c4a2b5b4a6c3a4bebcc6a8d1b328207989192000bbd0b6a3b7a1acaac6a52432205b2c00a2b1a9a4bca1adabc6a6d1b356601924,
  0xa4bea2b5b1a8d4b3d8c2d5d2cfc6a6cac714400b130e063d930f477b57692c022004709f8619222a751a469e0200c8aed4c2a5bfaca4bca1adabc7a6d3bb0e47,
  0xa2b9a302720f83140e0a1f0600b0b4a2a7c9b7b9a3c0c3c1a8a5bfa1adacc8a602831e721492690a0400c3c1c9c4aba9a5bfa1adacc8aeb4b0a7a3b9d1b6d3ba,
  0xd8b2997d170b00a9b1b0b4a2c8c1c4a7c9b7b9a3c0a5d7bda1adaba6c3a4bebccaa8d8af02831e0447720f06571d8b4a974b4839648c0d0a00b7c0a5a7c9b0b4,
  0x2f880400a5c0b7a3b9b4b0a7a2b1a9c8c3bec9a8d8afb8d7b6a4bca1adabcaa6140283721e0f0447064b571d8b0a0b0d152623640200a5c1c0a7c4a2b5b4caa8,
  0xe520f5d1e3d32125674090d00c806afd802bab7aca5a2b0a1aaa9caa3d7b20e520f5d1e3d0d2d5f54160a0002040600c7caa3c6cfd2d5d3d4d6d0d1d7d8302e,
  0xb7a1acaac6a59a09295b1400a9b0a5c8aaaca1b7a306b2d7bba4bea2b5b1caa80a0e5d521635781300a5acb7a3c8aab006bbd0b2a1aba9a4bea2b5b1c6a8d1af,
  0xb5caafd102baa2b0a1aaa9c6a30e0d620a520f5d1e3d94141b127f0929501300a5acb7a3c8a9aaa1b0a206020a0e520f5d1e3d0d13140d00d2a8c1caafd1baa3,
  0xa12186791090a00b2a5acb7c806d7d2a8b5caafd102baa2b0a1aaa9c6a30e525d13160a0f1e3d7f0929500a00acb706c8abadbca4a6c3a5c1bfd7b3d0b2d2a8,
  0xc80ab1a1aba9c9a4c2d7b3a7c4a2b5b4caa81e1f82920f584c451b7d0d00a2b0a906a3b7aaa4bcabc8b2d0b3a1adaca6c3a5c1bfc6a8d1af0e525d0f1e3d0d62,
  0xb4b5c0c1c4a7a5bfadacb2ccc9a2b1a1aba9c5d8b3cdbba6c3a4bebccaa8997d6a1311db5a551c318c1500cca5a1acc9c5dc6c130006c0a3b9b7a6c3a5c1bf,
  0xcaa8cdb2d8b3cca2a1a9c9c5136a07788c111cdb5a0700a6adbfdaaccdbba7c4c0d9a5c1cbd8bda1abcca8a4bec9c5ceaf133e6e6a47314941989c3a658e0707,
  0xa1aba9c9a6c3bebcc8a8d1d0d6d4d3d5d2cfc6a4cac7946a47191c9858418a3b3c901a00a6c3bfa7c4a5c1c0caa8d8c29499461900acadbfa5b5b1a6c3a4bebc,
  0x41278a92201900bad1c6cac1a5a8d2b7a3bbd02032859a292000bea4d1d3bbd2cfc6a3d5a8a5c1cac7d4ba8f902934889b2b2000bfadacd8b3a7c4a5c1c0a2b1,
  0x3f1a23328f66092300a8c1d2a5a1accac6d1af9a6d092300b3d7c2a7c4a2b5b4c8a81b457b2200cac4c0a3b9b7c9a7d8b8a4bebca6c3a5c1bfc8a89447199883,
  0xa2b1a1aba9c6a4d1af199341788c99228a481a20328f56090900d0b2b0aaa3a2b1a1aba9c8a4d8d7d612525730202000b1b5a2d0bba8bed2a4a1abcac6d1af78,
  0x5f2763338f66080e00b1b5a2cac0c4a7a5c1bfc9a6c3a4bebcc8a8d8d7d6998c781a19934148228a142309100900c0c4a7b5c8bcc9bfc1a5c3a6d0bbd2a8beca,
  0xb7aac8d7aea8c1d2a5a1accac6d0af998c093f4804825d050e9a6d080400c0c1c4a7c3a3b7acaaa5d8b8bcadc9a6d1bba8bed2a4a1abcac6d0af0e8c99093f48,
  0x8a1d580f5271053954641c0700a7c8b0b4a2b9a306a4c9a9aba1b10abdd702a8bcbec3a6acadbfa50d6a1547078a041d3958710f0400bcbea4c3a6c4c0b9a7a3,
  0xa6caacada1bfa5abbca4aed7c8aab7a306a7b9c0c90a076a631e825d4805646b360700c3bea80ab1c906b9b4c8a7aed7bda2b0aaa9a3a4bca1adabcaa6d8b347,
  0xc0a3b9b7c6a7d0ae042d0784731e1f17825d9258360933215181010900b0b4d7a6bcb3d0c2a4bea2b5b1a8d2a7a3b9cac6d102ba731b8d18427487290900bbd8,
  0xa5c1bfc6a80d2925910d00a9c8b0b4a206c0b9a7a3b7a1acaac6a5d0ae7152815b010d00b0b4cabab206acaaa6c3c1bfc8a80aa2b1a1aba9c9a4d8bbd102b6a5,
  0xbca8d7b2cc0ac9c5a1aaa906a3b9a2b4b0c8bba4d0aed3bdd5d2cfc6a7cac7042d077384096a134711928a49db165a52710d32249001389f0100bad102b8a6c3,
  0xc9a801041e1f820f407c01000abfa1adacc4a5c1c0a6c3bc06a3b9b4b0c8a7a4bea2b5b1c9a8016a9847408a711d0f770400d802bac0b7adaccda5c1bfa6c3be,
  0xc0c1a5c4a704980700031e0500b9a3b7a1acaac8a2b5b404a7c4a5c1c0c9a806aed701af825d407c9803050c0b0300014a04000a06a5c0a3b9b7c8a7c4a2b5b4,
  0xa3a8b5c4797008215605000904053d040005a6c9acada1bfa50a6a0a0009a4c9a9aba1b1a20a580b00060f090009a7c8b0b4a2b9a3067106000740090005a8c9,
  0xbca4609108050005b20603d01203000bbdd1070ac2bca1adaba6a4bea2b5b1c6a8d00104af0537436074080500a4c6a9aba1b1a2b60b02d1af0401d0a7b0b4b9,
  0x401d008010005a8c6c0c1a5c4a70395050006b8020ad125020005a7c6b7b9a3c0a5038106000bbdd1070ac23743050500af0401d0a8c6bfc1a5c3a603abada1,
  0x201a6c6acada1bfa50367010005af
]
private def cert13 : Certificate := ⟨8, 8, 255, 63, 110, 70, [0x8540429820b01056082904144209c104d, 0x90f04860242410b30858842b4215810a9, 0xa2c04fac27d213e509f204f8427c013dd, 0xb9085a482d1816860a318518428ba1459, 0xc72860b0305418220c1085ca82e4a1722, 0xd2d86954349e18f00c77063a831d218e6, 0xddf06eec35c81ae20d6e86b6835b21ad6, 0x10168809c40441d8b0ec2875fc378a1bc3, 0x112e8895c413a209b104b8824c41242033, 0x17ca096584b20258a121509090483c2263, 0x17d48bea05f4c2fa517cc0be5c5f2c2f95, 0x18858c19860ca306418318c18860662faa, 0x18ca0c64c62fa317718878c438621a310c, 0x1a7a8d29c641e320518ff8c65c632c3195, 0x1ad00d67c6b3c359d1ace0d3e469f034f7, 0x1c8d8ded46eb437091b840dc1c6e0c3705, 0x1e720ec8c76403a421cf18e78873c239df, 0x200a0fab87d503dea1ecc8f6607b2e3d95, 0x2054902a0814e40a6202090100807e403d, 0x240f91acc89d842bc20b01056882ac40aa, 0x69be34deda6f4d37969bc34ddda6ecd375, 0x69c234e0da704d38169c034dfda6fcd37d, 0x69c634e2da714d38969c434e1da70cd385, 0x69ca34e4da724d39169c834e3da71cd38d, 0x69f9b4fc9a7e2d3f069cc34e5da72cd395, 0x6a09b5049a822d4106a07b4fd9a7ead3f4, 0x6a0f35071a836d4196a0c3505da82ad414, 0x9f054f719a840d41f], c_13_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close13 : Refutes (483585, 1304496, []) :=
  check_sound (c := cert13) (by decide +kernel)
private def c_14_0 : List Nat := [
  0xcecdc9d5c8e9c6a37e072700dbdde2dfe0efe4e5ebec1814128f1800dbdde2ebecefdfe0e4e5232127ae2300ebecef3ff3f400e0dfefe5e4e2dddb393bb6f3,
  0xd1e8cde5e4efe0dfe1dcdbf39498f6259c2da64745bcf700ced2cfd3ccebd8929751f600d2e9e6efebecd1cecdc9d5c8cce8c792a03d3f2fa37e23189c7827f5,
  0xdbdde2dfe0efebece4e5474b45bd4500e9e6efecebe8ccf52325f93d3f9c3f00c9d5c8f7f87ef900c9c7ced2ccecc66f9209f800f723f700ced2cfd3ece6cce9,
  0xe8cc3bfcac23259cfd00e7e6edebeae8cc24269cfc00e0dfefe5e4e1dcdb393bb53b00cecdebc6ecd1c9d5c8a27dfa082f7bfb00c9c7ced2ccebc66f9208fa00,
  0x67c36700e9d2ceeecfe7e6edeae8cde2d5efecebfd3daff9a3acfeff2426a6b74bf900d2ccced5cde5d195a32bff00d2ccced5cde9d195a32dfe00eecfece9e6,
  0xd7c9d5c8dfd92b47b58129f27f7a544700e5d6e2d5e1dcdbece0d1ddd3c342b7bc2f29b24200e3e4dbdde2eddfd85ebff5534cf967fd00e5e4efecebe2dddb65,
  0xdfd97181544e00cdd5e3edcfe8d3e7d8ece9e6e0d6e1dcdbe5d1ceccc9d2c7e4c6fd5e3fa3f53b98b34ef943664241bc2b47906d034200efe5e4e1dcdbe0d1cb,
  0xa92426a62d3bfc4200ede3e9e6c9c7d2cfd3ccc6ced5cdefeccbd7c8e4ebd0e2dddb3fa3f55ebffd423df36faf9808ffb79e4b814e1b1fc54200c9d2c7cbd7c8,
  0xd2c7f16c6600e7e6edebeae8cde9d1452426a62d3bfc3b00c9c7d2cceece7194234ba95400edc6eec9180a8a4b00d5eecee7e6edebeae8cde9d1f53fa345fb42,
  0xd1e0dbdce1e50b2b47b518298af283170b00e0d1dcc7dfd8dddbe2e4caebd9cbd7c85145bd29f166734c6cc385800b5a810b00eae7ece9e6eec915168a6c00c9,
  0xf7983d2f0b0b00eecfd3ede3cbd7c8ebdfd0e2dddbe4d9d2ccced5cd45f4a93b299822ae4b815a19c556909eff1900e9e6ecd1f63d2f0b2900eaebedc8ddc9ee,
  0xbdc140672b00e8cde4e3edebeae5c6e2c823a629464a04852900e1e8cdede4e3a4a6462900cdcec8d5c9cce8c77e18a3239c78271900cfd3cce9e6ecd1f41923,
  0xdb5d5fbf4200cdc9d5cfd3e9c6e6e7d1ced2ccebd9ecead0cbd7c8e4e3ede2dddbeedadfd6f44260540ba37eb9231898193df6250929482c80935a201e814644,
  0x82325759c41200ece9e6e5e4efe0dfe2dddb1614128f1200c9d2c7cbd7c8e9e5e1dcdbd4e0d9477118825933c43255664b00ece9e661424700e0dfefe5e4e2dd,
  0xe1ced2cc9a90121200dfe8c7efe4c9d5cbd7c8e0d4e5e9d9e1dcdbb539127678147e82325759c41200dfefe4c9d2c7cbd7c8e0d4e5e9d9e1dcdb39275f7112,
  0xc7d2ccecd1ced5cdf42b61477194fa1245fb2fa01200cccee6e9cbd7c8e1dcece0d4e4c6e2dddbc9d2c7e5d92b61f4479471fa3d184b8212b5373203c56d5712,
  0x3d2f6e917b050500d2cbd7c8ebe2dddbced5cde4d0faaf814eff1fc59e1b1b00edebea142b620b0b00ebecef42632b00d2e8d5e9d14512f4b0b82d1400e9e6c9,
  0x233f183d949862f6b925099f482c80935a201e814644bdc140670b00eeede4e3e1dcdbcfd3e9ecd1c7ced2ccc9d5c8e6c612f445142b0bf53f3ba95efdbe981b,
  0x2b942371180587a70a1b00dbdde2ebecefe4e5dfe068696bc51400c9cfd3e9c6d5cde6e7d1ced2ccebd9ecead0cbd7c8e4e3ede2dddbeedadfd60512f4a37e19,
  0x5b1e464aa5ba0333576d0300d9e8e6e9cccec7d2c9ecc6cbd7c8eecdedebeaf40b2b719412b03dfa0518825b23082680a74a1e00c7c9ccd2cec8eecdedc6f40b,
  0xfa145b351b03b8482c8008179770521050c0ac0d22ae01888b550300c8cbe8e6e9ccceece3edebeacde2d7e4c6d4e5d9c9d2c71bf40b2b719412b03dfa051882,
  0xf0010100c7ee03ccedc61823799d0a0500cee9d4d5e7d1d7c8d3ccd2c7ecebead8e8daeecfe6caede4e3e2dddbdfc6c9dccbe0d9f412050b2b7194b018233d82,
  0x3e3cb00100d3cfccd2ce03c6c9e2dbddecd9ebd0ede4e3d5d7c8eecbe9e0d6eae7e6e8da23952b7d011899087b808f83615b1f13b8828d43416ac0670100dfc6,
  0x4ffa3e3cb30d0100dfe0ef64670d00ece9eae7e6c8eecdedc61823494887a70a0b0003c8c9ced5cde9ecd8cfd3ccedebeae7e6e8d223952b7d059901a0615297,
  0xa22b721881144948bbb95c1000ccd5cec7d2c903cde8c8e9c601a22b721895a686070b00ced203cfccc9c8d5ece9d8edebeae7e6e8d32395992b7d05010bb861,
  0xebea01a22b1072951209a062b10d1198973e1100cdcec7d203c9d5cbd7c8ebd91001a22b7218817b805a1200cdcec7d2c903c8cbece9eae7e6d7eed5edd90b01,
  0xf698383ac19b0f047c762c0b00e9c6ccc9ecd203cdd5ceeeedebeae7e6e8c701a22b1072951209a062b116183e3c781300c6c7c9d203cdd5ceeeeccacfd3cced,
  0x7a7f7282550f0001450b00010b0100d1e7c7e1c8d5c9c6e5caeacce2daeee3e4edd4d3cfd203ebcdcee6e9ecd7cba22b72951881140b10120916a062b1111397,
  0xccefe0dfee0bd5e7e6edebeae8ce776f9b96100cad992111b96062a80c00ece9e6e8ce2b61a81100eae7ece9e6eecd2425a71000d503c9d2c70bcbd7c8e0d9f2,
  0xa1021c9a0200d7cbc8d5d9c9c703ced2cce5c6e0e9d0e1dcdbf27a7f557295041a1dad0400c7e2e5e3c6ee0bcd770c0402a70c00d2c9c7e2e5cae1dcdb03cfd3,
  0xede4e3e2dddb01d1cbd7dec8dfd4ece9e6303ab628f27f84310f180c02160200c8dee8cbdcdbee0bd7d4c9d2c7d9ced5cde3c6e7d0e1ccf2848c8e04bb346e58,
  0xcccbd7c8ebc6044a72822b947123fa99525b9780080800ceccc9d2c7cdee0bc8edc60494712318a7870a0400c9c703ced2ccee0bd5edebea2b7295b9f8620400,
  0xccee03d2edebea020818712b95b1f8620400e6e9ecc6ccd3cfd1e70bd2ce03c7c902040818712b9519232c98f6092529020001eaed0bcec9d2c703d8ecd9cfd3,
  0x2b029d18615289970e2624ab1000ece6e9c6e8c9180223f8080a116107890c00ee03d2eae7e6c9e8ce0b08b16089a8270a00edebeaee03d22b62b10800c9c7ce,
  0xc7f1741000d3ee03c7ced2ccecedebeae7e6c9e8cfe9d802180c95999d2b0d106f9216262489ab4f0c00eed2ce03ecd8c9d3cce9caedebeae7e6e8cf0c990d95,
  0xe6c9e8cbe9d98214722b713e2e797b15898c590400d20bd7c8ee03c7df01d1e0edebeae7e6dccbe8c9e9d902040c72820f792b28f166105517158b89590200dd,
  0xe9d8e0dfefe5e4e1dcdb4f0f6465c20f00d9e9d8e8da14594fc00f000102d1ee03c7c9d5c8edebea043e2e797b170c00d70bd2edeb0102d1ee03c7d5c8eae7,
  0x8272045b2b051794802e0500c7c903e9ecedebeae7e602e8d27204612b3e3cb00c00c8d7cb0bc7c9ce03cfd3cceae7e602e8d2722b82040c942305993c0fb004,
  0x750600041805000be9ecd9ee03d2c7e8c9eb0102d1eae7e6cbd7c872822b04615b0c790571892e15800400d9c90becc703eeedeaced2cccbd7c8eb0102d10c79,
  0x700d2d5cbc8ecd9eb02d405c9cfd303cce904cac6e8daeae7e6ee0bd7ede4e3e2dddbdf01d1dec7712e3e7b800a61115b368907999d0d0e06c06abb46bd28f1,
  0x22a0a5522aaa904d0500eaedc7d2d10201eb04e8c9ced5cd05ece9e6712e3e06168907a00a610600ec04c6ced2d3ee03cce9d8eae7e6e8cf0995999d0d4f24ab,
  0xd206ed05d8ee03d3b10d53b4030007230a0006ccd2ce03950700052b060005c9c702d3ee03ebeaede3d5cdece401d1e2cfced2cce5d8713e2e062395999d26,
  0x301060b1901000102eaebed3e01000102e6e7ea3c0300050acfd3cceb0102d10803982e040100c60704eccdd5cec8c97ba00904
]
private def cert14 : Certificate := ⟨8, 8, 255, 63, 120, 73, [0x12eb897544ba625d212e8897404b9e25cb, 0x133d899e84cf22676133a899d04bb225d8, 0x135b09ad04d6026ae135689aac4d46267c, 0x13b689db04ed6276a13b409d944ec22760, 0x13d809e484f20278c13c509e244f0e277f, 0x13df09ef44f7827ba13dc09ed84f6a27b1, 0x14098a0485022280f14068a02c500c2805, 0x14340a0dc506a283114178a0b850582824, 0x14538a2985148289c143b0a1c850dc2869, 0x14638a318518828c2145e0a2bc515a28a9, 0x146c8a35c51ac28d214688a328519228c8, 0x147d8a3e851f028f0146f8a37851ba28db, 0x14a58a4ec526a293214940a40c520228fd, 0x67eeb3f719fb6cfda67ec8a57852ac2955, 0x67fe33fd99feacff267f8b3fc19fbecfde, 0x680c34055a018d00b680534025a00cd002, 0x6820b40bda052d023680fb4079a036d01a, 0x685b3421da10cd084683f341c9a0a6d04d, 0x686134301a17cd0bb685d342e5a170d0b7, 0x6872b4391a1c6d0de686c34349a1a2d0c3, 0x6894b442da20ad0ff687f343a1a1ced0e6, 0x68e734721a2c6d16268a5b4515a27ed12f, 0x692334901a410d20768f8347a9a3bed1d4, 0x6981b4b51a5a6d280693fb49f5a4e2d24c, 0x69fcb4fe1a7eed32f699734c31a616d309, 0x6a00b5001a7fed3fe69feb4ff1a7f6d3fa, 0x6a04b5021a80ed4066a02b5011a806d402, 0x6a08b5041a81ed40e6a06b5031a816d40a, 0x6a0cb5061a82ed4166a0ab5051a826d412, 0x9f2d35081a83ed41e6a0eb5071a836d41a, 0x27d3d3e7c], c_14_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close14 : Refutes (746529, 1568672, []) :=
  check_sound (c := cert14) (by decide +kernel)
private def c_15_0 : List Nat := [
  0x344a00bb93929ab7b6d3e754490095ad929e9cb697c85a4800b7b899b6bbbcbfc2c3c4c0c1bdbe48494a912d00b7b894b6bbbcbfc2c3c4bdbec0c12c2b2d7b2b,
  0x6b373288762a5a0093a2929c9ab695c0a397b4b098b596b2b1b999bdb3d34f48c9dfcbe0cde2cee4e649d04a1085893e490095afa298b593a6a5b999bdae6b70,
  0xb798c1ab2d706bdf4a453e853b785a823630877528760095afa298b593a6a5b999c0ae6b70363600a2af95b9a5a693aec2acb5b29996b194aaa8b898c3ab2d70,
  0x95913a5e43448f9100bfbbb7bcb8b6c1c0c4c3c295ad929e9cba97828139445e9100a2afa5a693b397b4b0b9c4bebdbabfbcbbb695b8c0acb5b29996b194aaa8,
  0xd12400bb9795adb7b6c8802500c4bebdb09ea8929d9bba96c1bfbb94b7bc9795adb8b6c3a93b6359245a7b81252400b7b897b6bbbcbfc2c3c4c0c1ba9c9e92ad,
  0x2018417b6f2a1800a3bda497b496b2b0b999c50e1485760093a6a295afadb6bea097b496b2b0b999c0ac2d49c56b76c848ca7ceccc07edcfee9185242530d2d0,
  0x1800b0a3b9b1b2969ca2a0ba9a9b92a1bdbec4adaf95b497c1a7a4c2b3bfbcbbb694b798b593a6a5b899c3ab2d492476c87cc548ecedee1a074e530e8985258f,
  0xd4ddedd6eed9db2000c4bda3b096b2b1b997b495afadb6bea0929b9abab3c0a494aaa198b593a6a5b799c1ab2d49c5241a0e768589c8487c074e184016676e28,
  0xbdbabfbcbbb695b8c0ac94aaa898b596b2b1b799c1ab2d706b453e853b785a8236307587282a00d3efe8d4dde9d6ead9db240097b495afadb699c8487cd3ebec,
  0x96b2b1b799c1ab2d6b5a823630798728280096b1a894aa93a5a1ba98bea378690f4700c1c0c4c3c2bfbcbbb698b8b74647904600a2afa5a693b397b4b0b9c4be,
  0x6b288542303640825f7d3a095e2800aabfbb98b7c4c1c0ae93a19b9ab994bc95929cb8b6c29f79902c374d60043000b9a2a693afbfbc95b8c0acbb94aab698b5,
  0x93a6a5b9992d244f76702a4647282800abbe2827f1f028009aa2a5a693b59896b2b0b9bebdc0b3bfbcb8bbb6b4afb799c4c3c2c1a095ad929e9cba972d4f7670,
  0x301d4d3000c09f93a29c9a95bb96929db7b6c1a33602506411300096b1bb9893a5b7b6c1a3c58b72112a0095b69a9c92a29328c5eb4f2800a2929c9ab69598b5,
  0x93a5a1ba98c4a3786913130096b1a894aaa5a1ba98c1c0c4c3c2bfbcbbb693b8b7c54678692a301b1c742a0096b69da895afa6a299bda793a1929b9ab994566b,
  0x70891330593b105472031300bb9896b1b7b6c19f3b8b033b00bb96929db7b6eb643b00c0c1c43c303000bebdc4c3c2bfbcbbb696b8b73b3d8e300096b1a894aa,
  0xb596b2b1b999c0a32d7859458903d0102a00bb929ab69fc1a098b593a6a5b7995403096e0300a6b5b2b1b99994a89d9bba96c0a3929abb9893a5b7b6c19fc52a,
  0x7d5b093600beabf127f02a0094a8929d9bb6beab97b4b098b596b2b1b999bdb3282dc556cdd5ced7d8dade27134a2a3085893e1300aa94a8929d9bbac4bebd98,
  0x9ab99495ad929e9cb897c4c3c2282d13cb766b704a382e468547425e2a3679902c37414d5c0d1300b9a5a693b598c0b3b4af9995ad929e9cb797c1a02d703640,
  0xa0afa6b999c4bd93a29a95ad929e9cba97bea42d182028c913d3ef76076b38535e150700afa2b5a6a5acb496b2b099bebdbaaabfbcbbb698b7c1c0aeb393a19b,
  0xd660f00c1c0c4c3c2bfbcbbb695b8b7393a82280093a19a94a8929d9bba96bea3c54e590f2000bdbec44645180093a6a598b596b2b1ba99bea3c5718a0f1300,
  0xb3071318682b200f013f480f0098a5aaafad97b496b2b099aea3a19bba94be9f93a29c9ab995c1c0c4c3c2bfbcbbb692b8b71318682bc57f86350f4e0128520c,
  0x929c9ab993a6a297b495afadba99bea4071318682b20480c52286c7f152a00bdbec438282800c1c0c4c3c2bfbcbbb692b8b70c0d660c0098b9a1a593aa949fbe,
  0xadaf95b4a89bbfbcbbb694b8b7c2aca796b0929e9db997c0a9c807287f6c2c21577b321f6225231f00bc97adb693a2929c9ab895c3a48151192c0098a1a5aa94,
  0xa5a1c4bd929c9ab9b4babe9f9894aaabc2a7af93a6a299bc9795adb8b6c3a407131870682b200f2aef0b2652286c7f15c81f057a29216a81190500a2a69399ba,
  0xb994bdaec29fb5b2ba9996b1bc9893a5b8b6c3a3d34f4b1d684d1834048a8c731215009a9b92beb394aaa1b998b593a6a5b699bdabd34b183f70686d260f00b5,
  0xafad99a29c9ab995a0c4c3c294a8929d9bba96bfbcbbb693b8b7c1a3157e520a0d591974d0110d00a4c3a397b496b2b0b8991912841900959ca2a7aaa1929b9a,
  0xa8d882604680400939abc96929db8b6c3a3d35565120f00949ba1a9c4bebda6a598b5b2b1ba99939abc96929db8b6c3a3d34b22420f718a0d5565120d0097b4,
  0x929b9aba94c2a0a3c3ac95af93a6a2b8990705d34b484fc9cbcdce0d7f86281e6b520c4e0f0a0412336a0400a0bcb6b596b2b1b899bdabc29f94aa93a5a1b998,
  0xbabeaeb296b194aaa8b998b593a6a5b699bdab0407d34b4f056c71183589776d260a00c1c0c4c3c2bfbcbbb693b8b71b1c740500b6ad97b496b2b0bea79cb9a1,
  0xa996b0929e9db797e7504c3123610f00bec499baa2a693af98a8aa94b196bda495ad929e9cb9970a071318772b20041a6c28480c145d0d00a19b929c9a95afa2,
  0x94aaa8989fc4bebd95ad929e9cb997c0a4c1ac0407300ac5131a186c77282f2b200def010b245ddfe1e3cae5cccf0fd01631250100a29c9593a19b9a94c1acc0,
  0xafadb6a398b5b2b19996b0929e9db997bda00701860a8a1804c8487cd3eb0e8962060b00b7b897b6bbbcbfc2c3c4c0c1bdbe4243448f0a00af93a6a2ba9996b1,
  0xc5d0100bda393a2929c9ab6950d060b040e4fcbc90600bda30604d3eb0e0d00bab498b5b2b19996b0929e9db997bda00701860a8a180d8962ef060600bab495,
  0x1d707000106d5070001d306000401c6010001c5c70400b4b2b0a89db696bea9afa6a29993a19b9aba9495ad929e9cb997070401860a0b0d06c55605226c4e28,
  0x300a866327780310166183090300ab070dbd260e000704dc0700070b0dda0700070b0dd807000194b69a9b92a193064b0d000195b69a9c92a293064f0b000706,
  0xbd01b4ad9e9cb9970695afa6a29993a1929b9aba94be0b0da72e05037e5d2d0c6c4e1e0300be070dabb194aaa8ba980601a3c0a4929e9d97b496b2b0b799c1a0,
  0x6183080200bb0601929ab6a0c09f98b593a6a5b7995408026e020004ac0b95afa6a2bd0d07abb596b2b1ba9994aa93a5a1b998302e036b2d268a68180300ac04,
  0x9c9e92ad959db096635e2f040003bd0d07ab94aaa1b993a6a598b5b1be0b04ac95afadbaa3c1a4929e9d97b496b2b0b799c0a085622d266818718a2f7f021117,
  0x418020099b9b1b296b5980389040098baa1a593aa9401690200020105010006020a040c080200a70d0bbd94b99a9b92a193959ca2524d1d0800ac040bbe97ba,
  0x1710100021802000203020098b9a8aa94b196037703000405040094ba9a9b92a193014e050004050400060c05000204040096b99b9d92a894035804002b0e02,
  0x401020100ab0d07be2702000201010099baa5a693b598
]
private def cert15 : Certificate := ⟨8, 8, 255, 63, 112, 68, [0x85504298214a1054082984140209e104b, 0x9f104f7827ba121d090b84834215c10ab, 0xa2f0516c28b414560a2a84fb427ce13e3, 0xb9205c8c2e3e171e0b4885a2c2d02145f, 0xc740638c31c418280c120608c303e1727, 0xd6d86b5c35ac1a5a0d2a0692831d818eb, 0xebd06f0037781bb80ddb86b8035be1adc, 0x104a08240411e20321016080883b141d84, 0x12c2890a44846241911310897044a42098, 0x17d30be945f322f9817ca0be4c4b2a258f, 0x18330c18c60c2303118180beac5f542fa7, 0x18ba8c5d06220310f18860c42c62143067, 0x1a7c8d3d4692c31fd18fe0c660632e3193, 0x1b848dc186e0a37041ad08d6806b3a34fa, 0x1cf20e78c73c039df1c850dd486ea2370a, 0x1ef08f6687b323d951eca0f34c76363b1a, 0x20539029880844041201f100f480063de2, 0x23511136c8556414e2079903c8815640aa, 0x69bdb4de9a6f2d37869bbb4dd9a6ea480e, 0x69c1b4e09a702d38069bfb4df9a6fad37c, 0x69c5b4e29a712d38869c3b4e19a70ad384, 0x69c9b4e49a722d39069c7b4e39a71ad38c, 0x69f934fc5a7e0d39869cbb4e59a72ad394, 0x6a0ab5049a822d4106a06b5031a7ecd3f5, 0x9eeecf7727bb73dda6a1035069a832d416, 0x9ef34f7967bc93de29ef0cf7827bbf3dde, 0x9f01cf8067c013dfe9efecf7f27bd33de8, 0x9f064f82e7c153e099f044f81e7c0d3e04, 0x9f0fcf8527c273e129f08cf8427c1f3e0d, 0x9f434fa127cd13e669f31cf9027c493e22, 0x13e87], c_15_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close15 : Refutes (746529, 1285792, []) :=
  check_sound (c := cert15) (by decide +kernel)
private def c_16_0 : List Nat := [
  0x6bb55a0ce702e5a4c35f329764a4481d329804040d44d0030580bc642edacb94498c044a00355aede6b361c2dd6fb81c44e26929583b00355aede70385c4dd6fb59b0371d0ed523a,
  0x69b79aae16fb75aed65eb4986c2632fd7cca5db817237771b950383683c726677934765b0e8813ae71513940f1173c9e6f57b1fd0a0908200d40815001c8e57313800c164301bade,
  0x361a6c46a33daad06737db8d90e86d3a9e1613400e16c359b4cf68b71b6e269b4978c85f32976e066030f46e319a41c36321a890390036db4d96834578c55d361b8c46a33d9ce2,
  0x72801ace168b2176bc62ae9b0d3623519ed568339bedc6c8dcdc631d96c3a1b4ea78587f00005ee4e00801a8cf6ab419cdf6e364f0790693800d35cb058abf1d0a8724d72004fc01,
  0x67b7db8d95db45a0c06eae46eee541b8706d153e5ca8e4681c5400642ed78c55d0e8c63b009fcb6e67380400d8623519ed568339bedc6c875f89d4f0b1ce00723ddcaf873001f4fb,
  0x70b81bcd76a86032990c001b0c969b2d78c85d8cc9e311e98066006ab41a8cf6737db8d9592c49e4f0034d88bc62ae874e4743b9eef80dbe8b64a1d93400e7268a854006b361c2da,
  0x19801a8cf6ab419cdf6e3654ca71c0a800011503c020067341aadd6fb85acd80603dee790780178c55d30590c0613197e2a1d134b63b19a25041915001acd87085430190037dbae2,
  0x6bb55a4cb702f578c55d02414b25a0f0165a0480190bb68b85b0d65e31574632f0ec565b3f800744e1c8e400e8731b8dc0026bf4dc007e3f89a006a33daad06737db8d97fa994e38,
  0x6f35584bf68b19acdd6bb01c0b95f32976d2618ccdc56748e4749e2e9fc569f100b5503654825009c0101d200b043a8d4eb083b1da090037da6c4682fc441b4202c00d66eb419cde,
  0x69b6198de6bb55a8cf6737db8d90590c8ab85a948200067b45b4e070b89b6dc6934ca0532aadc160067b45b4dd6fb85b2dc048b05c9f048018abc6734174e16c311b8db6d33dc4d3,
  0x6c359bcbf6d3459ee26e36c080545124b62215a1d3e2d28001a8cf6ab41bedc6cb3974fc4ea79d02c2e0f0943b1600182bf5e31574d85c9f8b6031e00178c85f3297665358404000,
  0x36586be652edbae05cb0590c069b4978c55d37d88e16c359bcbf6d3459ee26e36c703a163f4ac5048848d20704228925b110ad0e9f168ac00d95cb0590c069b4978c55d37d88e1,
  0x6b30d7cca5db75c0b948854246903821c62c002e98ad467b419cbe652f190e269b4976de6bb55bedc6c935fa563c1e49c6c33984403637aa4702b028ac00d76a301b6b94823c0a05,
  0x1f0c49e1b0033980ef79a31e0f17902400d271379b2dc69b7d88bc62b55a0ba6a33d9cbe6535d762a1b2a47033370e4741b11158129e2ebe4f067159bdca05280b00a006d301c2d8,
  0x5e2ed80da64375c0b97136dbedc6cb7982331d1b8722a1b2a470052d86c76793798d12a303820984b4a86c00bc62ae982c8603098cbf6c32da6c97a0ccdc391d16c7689250641282,
  0x68b697ed9622f18aba6eb31a0de5f3498e5e43078b05f231d4ee240d801c2d86b37db8d96d3459e0c069e80a0060b0178c85d8e802050da20c24a1e0ec020069b498aba6ab419cd7,
  0x5e2f994bb60b21b8b96d300187a07014c6691da2c30064886c36006637576ca5f321781b311a08c1b002e98abc63b8198be6f06c3c77240a4b41b0031dbacc5e3157428231603c00,
  0x70311b4bf47a4054810f88d0c1f00349c0db64b69a2cf180d468b315001acd870b3db4db6e345c4d36932176bc62ae9c0c427030f40e1d964e44932168462200359b0e167b45b6e2,
  0x249c1f0036172c1643001203458ec444a04801acd870b3da2da60b2180dc5cb89a6d2273d0187a0d824448b0c0183e2b0a02400d86e2e5a8cf6700c0c9715801a8d7603098cdb,
  0x5994763010124cc8856288944b23a84eab61504ca2b03b1001402412004c2e17a8012005e3217cca5db4d98653590c60006d3459ed568339bedc6c8ed56aa258b0001f771b9fe1f,
  0x329ac8a2e002f190bb0087cca6116404120a04801d0ee733f1faff8002800bc69b4994bb60b01b8d96635190d06730d9ad15f32d7ad65cb098cbf6c31dbedd71385c0de6bb54126b,
  0x5e31574e05cb2180d160b4d86d766b098cbf6c32c3e65358ec1609170814ab855950a44c5ba905e56301c84a1a3e9681089490a822af410f81000771b9fe2f002f190be652edb0cc,
  0x459647615003157ec164301acc43e224382a0031d88be652ed82c860361723c13074d68b0187c00d36fb2da0cd1e9015a09002f802de6ab85badf6cb89b8db6d33da8ca5db1da4c4,
  0x6c36db8e260b518ad70fa50f6930b89904170036186d46bb1584c65fb89b8db0904d349b410b43e0061b583e3b150482a12002e57cca5db85b0d66230590c05e3157415011a46e1c,
  0x7c95c3e2a1301c12006ab419cfa4c09800ce5f2f190bb61b85acd863b89a4c2632fdb4d167b79aed569b2dbedc6cb419a4e3a19426511304092825bab07a40292b43e005fb1984c7,
  0x190d52c2600359c0c46bafc38234287c00bc642ec1e3b1118c2e006432976e269b49bcd76637db8d96ab419ce16c359a2be5e31574dd5c994d63b1610c92ac2392ceab6289d81217,
  0x6eb11c0cb613197e4e061e81c051122c062b0a060342635190845639090be8110905001a00341bcbb68ae9a4c47032584c65f9b4e01f2f20034354086800c65fb59c0c96bb083e80,
  0x702ed94c16bafd8ad269b8972d860321b6dc67b68120f271e81c174580c56190a06cf6264a068546a241d812006b3859eda6db7182c06c2e5c4d35f32990bb66315a2bc6931dbcba,
  0x231cc2800042f994bb00b79aed55e31574e16eb7db8d96d33d8ec2632fda6c368b04123b0b9ac5c2005ae156562a1496e2507a0832114903c00d86e32da8cd1f0fd5c0f002f9a2cc,
  0x6014f476071a82e3b0f11916580181830274301800c55e32176e0623758ede5d164c6231417c2e0062ae978c85db75c0c76b311bcd76a850b263140a438a00a001c0dd663797848,
  0x1868360500361c2cf6d36db8e268b417cca5db59984e061e81c053b1d42806351102e05003519cd06ab85accf68b89b6be652edbacc60b2180bc62ae9b0dc5cb658eda5fad96a4e,
  0x68b3da0bc6fb71b2370e22c762a2c8300e6b082ace24b0a0020210080019cbf7e20c1e0002828140002b981c0002819f00900015ee060030580bc642edb0b904004120f459940a4e,
  0x68339b2b97d25d30e4078580e783c810080060b0190e16c359bab95f32976da68b3da0bc6fb71b214458ec54630601cd610559c496070031182c86031574e16c359bab95f32976da,
  0x6e364046b3c1e41a0300311acbb642f174c55c80c762a01164c61c0100188be652ed82c860361723c0e9ad1603018001c077e01c00057401c000907020020a0201000df6e3519ed5,
  0x900c00011d80400036032182014580400040100c0a030034db0c36a33daad06737db8d90884d6ab62901400057200c00070081010020100004037b80800be652eda8cf6ab419cdf,
  0x40407040a8020001018100702054040001809badf70950040001815aad76f2e006000102c0a00020200e06
]
private def cert16 : Certificate := ⟨9, 9, 511, 63, 126, 69, [0x12ec897584baa25d412e9097444b9e25cc, 0x13b009ad44d6626b01356099f44cf42673, 0x13c889e3c4f18278813bf89d984ec82761, 0x13dd09ee44f6e27b613da09ec44f602793, 0x14080a03050162806140289ef84f7a27bb, 0x14340a0e0506c283414188a0b450482813, 0x14548a2945138287614388a1b850d82869, 0x14648a318518428bd145e0a2c0515c28ac, 0x146f8a37851b828d7146a8a34851a228ca, 0x14a58a4d45208290214800a3f451f228f0, 0x67ee33f699fb2295f14ae8a56c52b02954, 0x680333ffd9fe4cff167f7b3f7d9fbccfdd, 0x680c34059a02ad00c6805b4029a012d007, 0x681634095a03ed01e680e3406da034d019, 0x684334205a0e8d0736838b4141a086d042, 0x6860b42f9a176d0ba685cb42d9a118d087, 0x6871b436da1aed0d46866b432da186d0c2, 0x6880b43f9a1f6d0fa687c343a1a1ced0e6, 0x68b1b4589a282d12c6892b4489a23ed104, 0x690db4835a410d20768f034729a38ed176, 0x6942b4a01a4fed273693834915a484d23f, 0x698334bfda5f8d2f86973b4b65a5a8d293, 0x69a134cd1a65ed32e698fb4c45a618d30b, 0x69ff34ff5a7f8d3fb69fd34fe5a7f0d3f7, 0x6a0335015a808d4036a0135005a800d3ff, 0x6a0735035a818d40b6a0535025a810d407, 0x6a0b35055a828d4136a0935045a820d40f, 0x6a0f35075a838d41b6a0d35065a830d417, 0x9f474f9ca7ce33e6e9f364def1a840d41f, 0x9f59cfaca7d613e9a9f4c4fa5a7d253e90, 0x9f69cfb4a7d7f3ebd9f5e4faee7d6f3eb4, 0x9f6e4fb6e7db53ed99f6c4fb5a7dab3ed4, 0x13ede], c_16_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close16 : Refutes (746529, 2086560, []) :=
  check_sound (c := cert16) (by decide +kernel)
private def c_17_0 : List Nat := [
  0xced0d4dddee1d6d7d1d2515254b82800d1d2e127282700d7d6e1deddd4d0ce282ba72800bdcdbe775000bac6bd604d00ced0d4dddee1d6d7d1d24c4d50b64c,
  0xb9d604f400bfc4c07cf300bac4bb56f200cad739f100c7d723b700d4d0d3cfcededbd8b8b7535400cad2375200bbbac0c4bfd1b9e3557b015100bfc4c07f2b,
  0xc7d7c5231b494900c5dec7d4cc1f26ad4900c7dbc5dacc28241dae2400d6d7e149484800d2d1e1deddd4d0ce484bb04800bbc8bc6af500515254b7f1f2f3f4b7,
  0xdeddd4d0ce3e41ab0c00ced0d4dddee1d6d7d1d20b0c0f7a0b00c5d2c727494b1921ae4900c5dec7d0cc1f26acae00d3cfd4d0cedcd9dedbd8a6a7292ae24b00,
  0x3b587e0a7a00beccbcc8bbd6ca7169385500d1d4d0cec7ddcabbbac0c4bfdeb936b8253b587e0a4100bbbac0c4bfd2b9e3557b020f00d1d2e13d0c0c00d7d6e1,
  0xc8bcccbebdc6ba0f0b71695f417aabaeb800bbbac0c4bfd7b9567c05ae00becdbdc6bad6c7765f22ab00bcc8d1d4d0cec7ddcabbbac0c4bfdeb90b556936b825,
  0x7a363600bdc6babeccbcc9d1cacecd5f71552c36b13600bbbac0c4bfd7b9e9567c05e6000f02e2e4e500e4e5e400e6e8e7e200bdbac2c6bfd2b95b81020200bb,
  0x70683b1d00bfc4c0bbc8ded8dbc5dabc480b690c3680272a1d55731d00dedbd8bdc6bbc4baddc90b0e5f5e58345500bbc8bcccbed1d6c90b71690fb82ce5e62e,
  0xc0c4bfd8b9587e063b00bbbac0c4bfd1b9597f012a00d4d0d3cfcededbd8b0af4a1f00c0c4bfdabadbd8dec5beccbcc8bbddca480b69710c3680271d65550e1f,
  0xe0bac4bbdddee1b9bfd3d4d63b048a8909171558933f3b00d3d4baddb9cfd0c1c2c6bfd8cb63643b0983949584463b00d4badcd9d8e0bb643b0d3f6d3b00bbba,
  0xc4bae0c0dcd9d88887091558933f4600c4daa03b00bbc0c8c1dad2c7beccbcc5dedbd8d7cad4c4274824a0498f691d19211f546e1b2a3b40399f2100d8d9dcc0,
  0x502bb7f5482449213b462a4a550d096162630d00d8d9dc3f6300bfc4c07e6200bbe06d6100b9dd090900d8d9dc0d0d00bad0625500bacf614a00d0cfbfddb9bb,
  0xbac6bd5d5700bac4bb575500d8d9dc151500b9d8060600bfda8b4600464a2a2a00bac6bd5e4a00bac4bb58460062212a3b00c9dd342a00bfc6c28421004d27,
  0x282a3157480c612a00c0c8c1906100bac4bb595700bcccbe7131004c4d27500d0cf54824493b2a0946061555575d61312a00c9d9313100c0e0936100c2e0995d,
  0xcededbd85a602db5b64f7200c0c8c18f70002a3163272864650c486d6e00bbc8bc696d00bcccbe726500bfc4c0806400bdcdbe766300bac6bd5f31004c4d5027,
  0xcdbdd1b9c2c6bf284c76512d37e274e4018174004870517245737a67f47e00bbc8bc676700c0c8c18d7a00c9d72f7300cbd7454500bbc4bdc6bad2c9d3cfd4d0,
  0xc9d22d2d007af37f8300c5d61a7f00c0da917c00bfc6c2857400cadbc9dacd4c283a32b456000b4d51747204730400bbbac0c4bfd6b9e9567c040400c9d2cabe,
  0x3a26b4b34f2300d8cac0d0d2c3dec7c2c6bfdacddbc9cfc453283c37e37b9d1026864cb432f09c2600d2dbcacfc4373ae3f09c3a00cad7c7bbc4ba39235a2300,
  0x1a23f02926ee668c5c82032f00edef2600bac6bdc4d3cfced7c9609ea62fe3722300bac6bdd6c5d3cfce601aedef7223aa1a00c9d7dad4cddedbd82f4c282354,
  0xdc295300c5dd1e3a00c8d3a83700262f030300b9d5030300bfe08c2f00bae0662600bac6bdd4d0ce60561a2f23a7f0e326ee721a00dcd9d8e0bdbac2c6bfd5b9,
  0x3a536066896600c5d11889004d5666234f7f87883a3c896600c8d4a98900cade3c3c00cdd0b28800c6d0a38700d8dbde4f4f00c6cfa26600ced0d4b06000d8d9,
  0x8b15068d8f914a330600c9dc333300c4babcc8bbddc558681e9100c2df988f00c0df928d000615558c1c0600c5d91c1c00c1e0968c0062218a8b00c9de358a00,
  0x2b111c262f0307371100bbd36b3700b9d90707005366877f8a37621c158c1c00ced0d4a76600c3d7111100ebea3300646e0d72732d7e655204567c702a743766,
  0xc4cf9c1100cecfd3aa0600646e0d7e6504702a7472738303f2677f03006e0d647e65525472732d2a0474701a5603067fec233311e2e403000c0b4d6556047c70,
  0x114f0400ced0d4b61100cecfd3b504006e0d2a647e65045674707c03e3061173f1158a3c1a0300cdd4b31a00e31a3a531c2f151500c0c8c18e1c00c4d09d1a00,
  0x1b00c5d71b190051b72d65040145151f0400c5d2191500d7c5d2cbbdbac2c6bfd1b9274c851d48154b1b1f435b81010100c6baccbcbecdbd5f714c2877150004,
  0x6221191b00c9d8301900bbc4bdc6bad8c9585e301500c6daa50d00bac4bb5a04006e2a0d03277401030004f501151f19451b23f40100bac6bd5c2300bfc6c282,
  0x3002a6e030c04f5274874015024490d071b4a21090100d8d9dc4e1b00030cf548046e2a2774015024490d1b551f235d070700bde0792300bfc4c07d1f001509,
  0x27034c0763090d918a4a1b1e0100c7dd251e00bdcdbe751b00d8dbde0e0d00bbda6c0900c9dabddedbd8c4babcc8bbddc54c0b4032780e58681e0700bfc6c286,
  0x3200c2da972f00b9db080800bdda782a00bdbac2c6bfdeb95e840a26001f7f3a1e232300ccd4ad2300b9d7052200bcccbe6f2100c7d6221f00010b1d610c576d,
  0xd8dec9d4c6becdbdddc75c82050b80863e4c596976076c0e9135a4752505000b4c3163367f1f21222326334f21000b2a082f32133300d1d2e1131300cecfd39a,
  0x150009087c1413320900d6d7e11414000b316341ab0dae0d00cad6380d000c576d4c736328650705091f0d918a1a4a1e0700b9c0c2bfe1d7d6c4babcc8dabbdb,
  0x3a230a0a00bacdbedbdeb9dabdc1c8c0c9c2c6bfe0c4dddcd9d8d3cfcec5d1c7d0cc0b765f800e0a788e303f84a12529a61820ac0a00b9de0a1a009115191e1b,
  0x500cbd6440d0036ae7f7a67220a00010f1d0b4c2131ae2707080700040b0d090a08080033081408000b2a2f080800040b316336151a0a2662190a00040b3163,
  0x6a900f050001070f0b2705030803000c576d4d03090a911a621c3a0300d8dbde400a00360a050e608915020500cbd1421500363a0d260e00cbdd470d000d7f05,
  0xd1ddc9d4d0ce2c34b60800c9d62e0700c9d12c0500c6bdbac4bbd1c9590c5f05022ce4e20200e1d2bcbbc1c8c0bdc6bad1c93d6a900b025f2c0200bcbbc1c8c0,
  0xcf5482449463b050700d8dbde16050001030300141303050300ced0d49b0500dddee1170300010b1d0f360331570205e60708110d091c1a0200bbc8bc680900,
  0xa0a00c3db120a000c030a7c0300020704560c000c026502000b480c000a03700b00040c0a000a0204040009270a000803740900074c08000203014d5027742b,
  0xe3050007020408032d528803000304023c030005031c0300050b093a05000304078b0500030105030008074f08000a0d080e0800cddab40e0002280d00030102,
  0x503010402060100d7cad2c33910540600030c0603000305070500bfc4c07b070003
]
private def cert17 : Certificate := ⟨8, 8, 255, 63, 264, 47, [0x12ea8974c4ba425d112e80973c4b9825cb, 0x13b089ad84d6026ae135689a8c4bb025d7, 0x13ea09e484f18278a13c489dfc4ed42766, 0x140289f844fc027de13ee09f684fb227d5, 0x14170a0905024281114078a02c50142806, 0x14378a1b850da286914340a0dc5062282f, 0x14410a1f850fa2875143a0a1cc50e42870, 0x14548a29c514c289c14450a224510e2883, 0x14780a320518628c214608a2f4517828af, 0x149d8a4d45266293214940a40c51fa28fa, 0x67e9b3f499fa2cfd014af0a56052aa294b, 0x67f3b3f999fc8cfe367f133f859faccfd5, 0x6804b401da004cffc67fb33fd59fe2cff0, 0x681e340e9a072d02f6814b4089a018d00b, 0x6834b416da0b4d058682ab4135a07ed03e, 0x6859342c5a15ed0ae6856b42b1a10ed06f, 0x6866b4331a186d0c26860342fda17cd0bd, 0x68743439da1cad0e3686f34361a1a4d0d1, 0x68a534515a25ed11e688eb442da214d105, 0x68d534691a346d19f68cf3458da2c4d14b, 0x691fb4821a40ed1ea68f23477da3bcd1b0, 0x696a34b4da596d2c5696034a01a4fed240, 0x6997b4cb9a618d30b6981b4bf5a5f0d2f6, 0x69ff34ff5a7f8d3fb69fd34fe5a7f0d3f7, 0x6a0335015a808d4036a0135005a800d3ff, 0x6a0735035a818d40b6a0535025a810d407, 0x6a0bb5059a82ad4146a09b5049a822d410, 0x6a0fb5079a83ad41c6a0db5069a832d418, 0x9f554fa9e7d4b3ea39f504fa7e6fb8d420, 0x9f5bcfada7d6b3eb49f594fac27d5b3eab], c_17_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close17 : Refutes (483585, 1552288, []) :=
  check_sound (c := cert17) (by decide +kernel)
private def c_18_0 : List Nat := [
  0xa8adaeb1b4b5b6b2b3afb046474883460096afa58aa7859897ab8bb8b92a123a66c20087a19f89a688a4a2ab8baf9e74792a2a00c0c2c000b7d7c1c300c3c1c1,
  0x13b9d70087a19f89a688a4a2ac8bb09e757a2bc200b8b9c24647488300a0b0a589a687a19fac8b2f3b7548008598978aa788a4a3ac8bb095677d0e4700a9aa8b,
  0x40121f624b340b590c009ba198948b85938d8cac86b6b0af879f84908eab89b8b9c2d74020634c340b580c00b3b2b6b5b4b1aeada884aaa90b0c5e0b00b096b8,
  0x701d00a0b499ae8a869caaa8321d701d00ae868da899b49b879f84908eaa89541d22575400969ba198948b85938d8cab86b6b0af879f84908eac89b8b90c462a,
  0x8eac8983b8b9462a4012621d345922001d061d0092b006e9060097a794988593848d8cabb59289a687a19f8ba5b49bae8a869caaa84662660b4b540a1d733e22,
  0xa9c3b8b9c0830c22c247d740632a34580b324c6f821c213f33770c00a5b3a0a6a18b879f84908ea989b2923d31725607320096a1859894ab8bb6b0af879f8490,
  0x345832823f3373570921008593848d8ca886bf493e00c7c521000cbfc10c00a198948bb6b0af908eab8593848d8cac869caeada88a99b39ba5b5a0b189879faa,
  0x540089a88e90849f875549000cc4c6c821000c210c0092b489aa8e90849f878ba1a6a0b5a5a98aa8adaeb1abafb0b6ac949885213eb7b88322b9c247d740632a,
  0x93848d8cac869c8ab399b5a0b1aeada887aaa93e133b634c326f821c33783600b3b2b6b5b4b1aeada887aaa9353678350085989489a687a19fac8bb096637513,
  0xaeada887aaa09eb39988a3869c9aa98a3e21c3470cc05574580b36757a0e4c1e78312c1c6b2d009ea0b59988a3869c9aaa8a2d331e6c1e0096b0a5a198948b85,
  0x8d8cacb1aeada887aaa09eb39988a3869c9aa98a0c213ec055c34754352d40127a4f0e0b4c1e78312c1c6b1e00908eaba19f89a6a4a28bb0958593848d8cacb1,
  0x8baba2a488a689793600968aa7859897ab8bafa5463e12661d3a2d0089a69f87a1859894ab8baf967462122c00909fb6af9689a6a4a28b948eabb095859384,
  0x9c86a3886e29002829562800a9aa86a8adaeb1715600b4b5b6292900b2b3b628280086ab8c8d8493854b4b008bab979885a78a66550095af0d0d00afb0b63737,
  0x59450087ac8c8e849485504400463e0b2d36370d554b2829432d00434445564300a9aa8aa8adaeb1825600b4b5b6454500b2b3b6444400afb0b64343008aac9a,
  0x8aac9397859c866156009bb0202000afb0b6405000bf2d2d0087a88c8e8494854d2d0021c30c3ec0491e462c352d4445131e0096b013130089ac8e90849f87,
  0x701f273629373600afb0b62727009baf1f1f004b520d700088ab8d8f849a86525200556c0d6e008baba3a488a78a7c6c000c21c0491ec350132036560d43556b,
  0x351ec3370d6b4f13200b4c0d0086ac8c8d8493854c4c0087ab8c8e8494854f4f008baca2a488a6897a6b000c212dc04936352c36001e21c30cc0496b450b6e43,
  0x1e2dc0493646475443350d6d1f27710b724c770c0095b00e770088ac8d8f849a8653720089ab8e90849f875871008aab9a9c86a3886d6d000c2d21c049364654,
  0x87632100afb0b616160092af0505000cb747436ec9cacc54830d356b77376d1e284c020b714f210d0096af12210091b00202009daf231e00a5b03b0d000c21c3,
  0x8c8e8494854e4e00a8a99f8789ad763b0091b3040400a0b3313100233625e6e725009db2252500ad8a869ca9a8e86f3600a8a99c868aad6f23008bac949885a1,
  0x89879fa9a8b9765400a5b33d3d008bac9fa187a689754f000cb7b80db949c0c4c947436e057028e2714f16214c02e3e4e52531043b4e14310096b214140087a9,
  0xc9b847436e0db9ba49bbe2c005bcc470283135214f777202e3e4e5253d04545b1bbe4abd020086a98c8d8493854a4a0099b21b1b0089a98f9084a2885b5b00ad,
  0xa18b879f84908eaa89b492c22b347d2fd6d55fb8b940587432823f33735709090091af0101009db0240d009a848f8d88869c859793ac8ab09553610e05000cb7,
  0xb6b0af879f84908eac893eb8b909462a401266623a34591d090087a1859894ac8bc209d76309009ea788a4a3ac869c859793b6b0afabb1aeada88aa9a5b5a0a6,
  0xb23c1d008bab949885a187621b008bab9fa187a689741500350e45443b4e120e0096b3151200a0b2300e0091b20303003e09b70900968aa797a1859894ab8ba5,
  0x50d287001e3e4e50923360ee6e701009db3260e000cb7c9ca02466e4306050d287001ccd1d409b8babbbc030e151b1d16545b441cbe4abd090099b31c1c00a5,
  0x600013e050001bf0200b702460101006e430156297701000cb701050b7002c90d2801000c01b702466e43c9050d22492c3545441305000cb702466e43c9e206,
  0xa8adaeb1811800b4b5b6421700b2b3b6411600a0af2e150099af191300010e13150e00a9aa85a8adaeb16a1500b4b5b6181300b2b3b6170e009eb02b0900012d,
  0xad51230007031c1d22070095b31022008ba9a3a488a78a7b1d008ba9979885a78a651c0092b20707000c050602c9ca6c2a1b131552cc0b451617181900a9aa89,
  0x2671cc1617182600a0b02f2600afb0b63425000555191e24008aab9397859c866019000c05060102c9562937090e19461ec26d52072312225b0900a8a98c8485,
  0x1c0089a88f9084a2885a14000c060102c90943240e4c0b26466c2a04230f145b090043466c28041c1d0f040095b20f0f0092b30828000c06c943240ecac22125,
  0x564c430b042125710f1f6b6d1617180400a9aa88a8adaeb1801800b4b5b6391700b2b3b6381600501617180f00010243466c5504231c0f0400a8a98f8488ad5c,
  0x1e00a8a997858aad681d0005040e241817291e074b1c00010217290409231c221800020106040e091443552446164817008ba8979885a78a6416000206050914,
  0xad85848ca9a8e1d3c94d645a1748677d10d0511000ad88848fa9a8e05c17000201d21300050601181729040e09241c1b13154b031d1e220300a8a9a3888aad7e,
  0xb01a09000305270400010609040e03161046551b15030002050601130c14d8d9dadbdccb16ddcddecedfcf101000948e87a2908f8998978aa788a4a3ac8bb395,
  0x22315121200a8a9908489ad5d15008baca3a488a78a7d13008bac979885a78a671000090503020106204f450d0b161510710b00a5af3a100003060509090099,
  0x3011610000d010ceb0d00030cc90c000302ea0d000f03050d03000e09210f000b0e0e000704190b00020c05030604430b14c90dc210130f0e122a4b07070001,
  0x200b5b1aeada884aaa9b3920a5ef20808000e09440600050302f10500061005f005000d1206ef06000d010cee0d000d1206ed0d000c021412000d1005ec0d00,
  0x5010b0203010095b411030007046d0200020301060100a8aa98858bae69060002030c050500a8aaa4888bae7f050005020f0608
]
private def cert18 : Certificate := ⟨8, 8, 255, 63, 212, 61, [0x855842a8214c10a508280413c2096104a, 0x9f184f8827bc13dd09100485c216410b1, 0xb4a05a2c2d02145b0a2d0515828aa13e9, 0xc0f860782e56172a0b9205c8c2e3e171e, 0xd2a0692831d018e70c718638830541824, 0xdde06ee0376e1ae30d6e06b5c35ac1a5d, 0x1016080883b1a1d840ebd06f1037861bbd, 0x11290827041362095104a08240411e2035, 0x12cc0963c4b0a242c12118906444ca225c, 0x17d58bea85f4c2fa517cc8be605f282f93, 0x18878c4346216310a186e8c19c60cc3030, 0x1a7c8d3d0692e327418fe0c64c63243110, 0x1ba88dc286e1237051b820d6846b4034fa, 0x1d8e0ec6873c839e31cf08e77c721637ae, 0x20020f7a07bc23d9a1ecc8f65c7b2a3cd4, 0x21561053c81e440ab20551029880844041, 0x69bcb4de1a6eed37669ba9203c8d4644dc, 0x69c0b4e01a6fed37e69beb4df1a6f6d37a, 0x69c4b4e21a70ed38669c2b4e11a706d382, 0x69c8b4e41a71ed38e69c6b4e31a716d38a, 0x69f834e61a72ed39669cab4e51a726d392, 0x6a08b5041a81cd40c69fb34fd5a7e6d3f1, 0x9ed5cf6a9a840d41d6a0e35059a82ad413, 0x9ee6cf7327b733db79edacf6c67b5f3dad, 0x9eebcf75a7ba93dd39ee94f7467ba13dce, 0x9ef24f78e7bbf3ddc9eedcf76a7bb33dd8, 0x9f094f8427bef3df59ef94f7c67be13def, 0x9f144f89e7c473e209f0f4f86a7c2f3e15, 0x9f31cf98a7cc13e5e9f2e4f9667cab3e54, 0x9f44cfa1a7d093e809f3ecf9ee7cf13e76, 0x27d1d3e8d], c_18_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close18 : Refutes (746529, 1421216, []) :=
  check_sound (c := cert18) (by decide +kernel)
private def c_19_0 : List Nat := [
  0x3f3263188f94660947906600abb1a2a9b2bfadcba5a1acc6c5d3b3cfbba6c3a4bebccaa8e0545912656916328a6900a2b5b4a7c4a5c1c0caa8cfb2da7b9810e7,
  0x759400d6b3d9cfced5d2d0c6c9c7d4afd8d3d1a6c3a5c1bfc8a818448f9d0945900900b2cecfbba4bcabcad6b3d5c9a1adacc7d4afd9d8d7a6c3a5c1bfc8a814,
  0x9a3f9a00abcbb2cda9bfadcca5a1acc5a6c3bccad3bbd9cfced5d2d0c6c9c7d1afd8d6d4a4bea2b5b1c8a869e05412407c141d5b0d66646a098a343b738d073d,
  0x7db64dcdedd3f00d4d6cecfbba4bca1adabcad3b3d2c9c6d1afd9d8d7a6c3a5c1bfc8a80d9a413f3263168e930747900700d5d2c9d0cccbc5a5c7c6d9cfce9b,
  0xadacc5a6e054db64dcdedd6900cfb2da101000a6c5acada1bfa5c8a9a2cdd1d3d8c6c7cbccd0b2d6a4abb1a8cac0c1c4a7b4b57b98e7e05469949a147c1cdf5b,
  0x3b738d4c3d750900b2b1d0cbccc7d1cda2a9c8c5d8d6d4cfbba4bcabcaa5bfa1adacc6a6d3b39a14e0547c5a1cdf5b0e6932076365160700a4a9abb1a2a5bfa1,
  0xd6d1d32f3031851200cbb2cda9bfcca5acc5bca1adabcaa6bbd9cfced5d2d0c6c9c7d3d1d8d6d4a4bea2b5b1c8a810e0540712407c59141d5b0d66646a096334,
  0xae4012805f32348c36215e7f030300b0aaa3bacfb6a2b1aba9caa4a8c1cda5a1acc8c5d8afe04e54e1281fe258e3e4e5996b0b0b00c7c9a3c6d0d2d5d7d8d9d4,
  0xa2b1a1aba9caa4cfaf1209400bda5f035814e6060300d3d1d8d6d4d0cccbc5a1c7c60d0e6d1400c8d1d8cfd3d0cccbc5a4c6bbd6b6a1acaaa5c0a3b9b7c7a7d4,
  0xaba9cacfd6bbd0cccbc5a4c7d3b6a1acaaa5c0a3b9b7c6a7d1ae3f097212039a410b5f80da065832368c205d7e010100cfaf14e6060600d8d3d1a3b7acaac8a5,
  0xd2a8c9d0cccbc5a3c7c6d6ba01813f4b28a0842c0b00b7aca5a2b0a1aaa9c6a3d1b25d4f110900d5d2c9d0cccbc5a3c7c6d9cfce85842e0300b4b0d8d4c8a2b1,
  0xcccbc5a8c7c6d9cfcea09f4b0b00acc8a9aaa1b0a2a7cab7b9a3c0a5d6bad3afd0cccbc5a8c7c60181123f06515f032c09080b9f0900a7cab7b9c0a5d9cecfd5,
  0xc0a5bab6d3b8a6c3a4bebcc6a801813f2a2024860900a7cab9c0c8d3afd6baa2b0a9a3b7a1acaac7a5d4b20181123f065f51092a0b0a2c505e130600d5d2c9d0,
  0xb5b1a6c3a4bebcc8a8d8b30609016875881a0900a7b7b9a3c0a2b1aba9a5bfa1adaccab6b8d6baa6c3a4bebcc7a801813f5868090321262c870900a7cab7b9a3,
  0x9d0100a7b7b9a3c0caacada1bad3b8a4bebcd1bbc3a5c1bfc8a8d6d4d9d8d7d5d2d0c6a6c9c7010668813f2a240b8e864d09339046479d1400caacada1bfa5a2,
  0xd0c6a7c9c748494a9e0600c0a3b9b7a7a1adaccabad6b8a4bebcd4bbc3a5c1bfc8a8d3d1d9d8d7d5d2d0c6a6c9c73f0181066814032c260b878f4c0935904547,
  0xc8c0c4a706d1a2b1aba9c6afada3b7a1acaacad3bad6b8a4bebca6c3a5c1bfc7a8d4bb0b4c977a114033550868602a0326878f350900d3d1d6d4d9d8d701d5d2,
  0xc1bfc7a80b4c977a401109881468081a13178f0900a7c4b5b4a8d0a2a1a9c7c6d601ae795c041a00c7c9a6c6d0d2d5d7d8d9d4d6d1d34546479d1400b2b4b5d8,
  0xbebcc8a8090b4c977a08651f13741a3515881a00d0a1acc6a7c4a5c1c0c7a8d601ae6c96041f00b4b5a2c0c4a706d8d1a4bebcc8a1adaccad3afb2d4b3a6c3a5,
  0xacada1aab7a3c0c4a706d1d80b4c97091a1f60682a14038826878f350900d8d6d4419a1f00b4d8c0c1c4a706d3afa5bfa1adacc6b2a2b5b1c7d4bbd1b3a6c3a4,
  0xd9cfce6e6d0c0c00d4d8c8c0c4a706a3b7aaa1adaccad6bad3b8a6c3a5c1bfc6a8094d971f60682c032a248e0b00bbd4a8c7bfc1a5c3a6bcbea4b8d6c8bad3ca,
  0xbcc8a8a5bfa1adaccaa6d6afd301ae094d977a0b11407873338814680a020c1a00d6afd301aea7c4a5c1c0c6a8090b0a0c0802950b00d5d2c9d0cccbc5a1c7c6,
  0x9080800bad3d6a5caaaaca1b7a3d1d8a8c8c0c1c4a706d44d970b401a08602c2a030800d6d3af1a090a080c0800b2d4d8c0c106a7c4b4a2b5b1c6d1bbc3a4be,
  0x8071110324094326707f130300cccbc5d5d2d0c6a6c9c7d9cfce9c9d440900a3b9a2b4b0a7d6b8d301c2cccbc5d5d2d0c6a6c9c7d9cfce036f26429c9d440300,
  0x1007070008a3caa9aaa1b0a2a7c8b7b9c0a506d1d3d803408012531094030008a6c3c1bfa8a1acaaca06c8d1d301c2d6b8a2b4b0a5c0a3b9b7c7a7d4b2926012,
  0x247e0300a8bfc1c3a608caaaaca1c80601c2d6b8a2b4b0a5c0a3b9b7c7a7d4b20760127180924326707f130a0006a5c0b9b7c8a7a2b0a1aaa9caa3031f801253,
  0xd2d5d4d6d8d7d9d1d31c1e1d7d0900d3d1d6d4d9d8d703d5d2d0c6a1c9c70d0e0f6e070008a6c3c1bfa8a1acaaca01c2d3b8a5c0a3b9b7c6a7030792600a0942,
  0xa4bca1adabc808a6c3a5c1bfcaa8807109770a6214920c0d00d4d6d80b410c00d8d3d1409a0b00c7c9a4c6d0d2d5d7d8d9d4d6d1d33c3d3e8d0a00c7c9a2c6d0,
  0x9780292b85272d8991380b00c4c1a806a5c0a3b9b7c8a7d4ba0e0b97802b0b00ae0301d6a7c7b7b9a3c0a5aaaca15e7f040e00c0b706a3b9b4b0a7bea2b5b107,
  0xb0ca080b778a0951577a292b852d2276891b0b00a1adab0708cad8d6c406c0b9b7c8a7d1d4d5d2d0c6a3c7b8d7baa4bebca6c3a5c1bfc9a8d9bb0a6214920b41,
  0xaba907a5bfa1adacc8a6d4bbd7b6d5a8a4bec9c7778a0914576735228b0f00b3d9a8c9bcbea4c3a6b1b5a2b6d7bac7a3c6d0d2d5d4d1c8b4c4a706a9aba107aa,
  0x137774793a0f00d1d5d2d0c6a3c9c7d7ba0e0b29852d0f0f00bbd9a8c9bfc1a5c3a6bcbea4ca08b8d7c8abada1070f0a621427928991380f00b508c3bccaa2b1,
  0x35748718100007a1adabc8d4b808a5c1bfcaa6c3a4bebcc7a8d6bb0a621425928736100006a5c1c0c8d4b208caa4beb1a7c4a2b5b4c7a8d601bd0b0e0f7a9709,
  0xa608bcbea4c8acada107abc201d6b8d4c7c0c4a7108f96254362678a92371000b3d6a8c7bcbea4c3a6b1b5a2bbd4c8acada1bfa507a9abca0810778a09145767,
  0xbb0ba6c3bcc608a4bea2b5b1caa8d3b30c92140f62330a738677160b00a6c3bfa7c4a5c1c0c6a8d301c28e95420f000d0b0b000b0f100b00bbd8a8cabfc1a5c3,
  0x5710000f0a10000ca8cabcbea4c3a6088a0f000b140c000ba6c8acada1bfa507670b00d406ba0d2b1006000ba8c8c0c1a5c4a706970600a5c1bf07a1adabc8d1,
  0x3aed301bdd5d2d0a6c9c7a2b1a1aba9c6a4d1b309770a6261048202399d55150200b1a1aba9a4a3b9a2b4b0c7a7d60103ae567004110010a4c8a9aba1b1a207,
  0xa2c7b9a7d5b3100bd7b80dd6a6abadbca4d4111761040227198352050100b3d4d5d2d0c6a6c9c710d10b0db811179d0223020007c8a8cab5be08bcadd6a7a3b9,
  0x102bb030fd63601000ca8cabfc1a5c3a608920300060e020006010100ae0301d9a3c9a9aaa1b0
]
private def cert19 : Certificate := ⟨8, 8, 255, 63, 89, 61, [0x855842a4214c105a082a0414820a0104e, 0x9ef04884243812160906842d0215e10ad, 0xa2f8517428b6145909f384f9427c613e1, 0xb9205c7c2d2a16900b450519428c81463, 0xc71860b0305018260c12060882e581728, 0xd2c8694c349418f00c76063a831d018e6, 0xd7306b9435c01ade0d6e06b6835ae1a5e, 0x1015880883b1c1d890ec1875e837821bbd, 0x12110899844c2225b112908264412a2031, 0x17ca8be505f26259412c709614485a2428, 0x17d58bea45f4e2fa617d28be645f302f97, 0x18338c19460c63062181b0c0cc60623030, 0x18cc0c6586328319318c90c440621c310c, 0x1a7b0d3d4694e349619010c7fc63fa31fc, 0x1b828d6846b40359f1ace8d67069f434f8, 0x1cf10e78073be391b1c850dc286e103706, 0x1ecc0f6587b2a3ce41e698ec9c764039e4, 0x2020100f8807a401420018fac87b343d99, 0x2055902a4814e40a6204b1024880844041, 0x240f920388d6644ec226d90af085564150, 0x69be34deda6f4d37969bc34ddda6ecd375, 0x69c234e0da704d38169c034dfda6fcd37d, 0x69c634e2da714d38969c434e1da70cd385, 0x69ca34e4da724d39169c834e3da71cd38d, 0x69fa34fc9a7e2d3f069cc34e5da72cd395, 0x6a0935045a820d40f6a06b5031a7ecd3f5, 0x6a0fb5079a834d4196a0c35059a82ad414, 0x9f01cf7b67bd73de99ef2cf78e7bc2d420, 0x27d173e0f9f06cf82a7c113e05], c_19_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close19 : Refutes (483585, 1820080, []) :=
  check_sound (c := cert19) (by decide +kernel)
private def c_20_0 : List Nat := [
  0xb1aa9aa4a2c39dd7cac9d5acd69c9ba9c4c29321d9db0a5216146d6d00b0a59e9ba9a3a29c9db59aa6a4be9f554c5bd9dad900b1c9b3c7a19fbcc1be1e2392e5,
  0xc0c3a0bfcbcdd0ccced4d3d7cfd1464745974500a5b09fbc9ebab8c4a1cad7a8aaa4c39d9ba99aa3a2be9cc9ac58e56d408a4809e2524c11da00d2c8c7be9fc1,
  0xaac3a1d7cac9ac9cb29bada9bea02b7a5820801cda8d466f446d11691100bcb8bd9ebab9c3a1d3b1d7cac99fd2c8c7bea0c2c1d5bb45898d1e204493963e4600,
  0xccced441424100d1cfd7d4d3d0cdcbbf9fc3c04243944200d3afd1cfd4ceccd0cdcbbf9dc3c01c3635874600a3a59ad4c4b0b19fbcb5c1d3afbd9ebab99db7ae,
  0x4a991100b0a5c3d4d3d7bc9ebab8d5a8d2c8c7c2c9b3a9a3a2be9ccaacb79baeaac4a19db59aa6a4c19f2b581162890a0d09678a0898234cd91270465c411100,
  0x41100ccced4292a2900d1cfd7d4d3d0cdcbbf9cc3c02a2b7e2a009cb2b0d3b3a0bdb9d7bb9fbc9ebab8c4ceccd4d1cfd0cdcbbfa1c3c02b7a1125898d3f8a49,
  0xc9afd5b6c89f9db5c2be2a456a4404967b623e1e9313521a33842b00b9b2a09cb09aa5a3c39ed7a77957042a00a7d7a0c4b0b29cb99ea3a59ac311795729587a,
  0xbf1e23e2650b0c663300a0b2caa7c79ca3c1ceccd4d1cfcbc6c5be9ac0bf457b02590b0c660200a9adcad7a7a09cb29eb8a6a5bbb1d2c7c1d3ac9baa9aa4a2c3,
  0x9ebab8c49baa9aa4a2c3d4d3d7cad5b3d2c8c79cc2c1b1c9af9fbc9db7b5bea143138a524b4898267d1e1a7f3f00b1c9b3c79fa6c1ceccd4d1cfcbc6c5be9ac0,
  0xc9b3a5c3d4d3d7a8bc9ebab8c4a1cabbc79f9aa6c1be11587a456a2a2b8d0223e2e3e433620d098a413d652b00d4d39fbc9ebab8c4a1d7a833433f8a093300ac,
  0x5590b0c660200caa8e2060500c79cb2c1bec4cabbd7b1a0bdbab9a19eb89aa6a5c39fc9a82b281145027b63443d228dd962e2050200a3b09cb29bada9a0bdb9,
  0xaeaac3a1050d094d598924e3e43c5b6530136f0600cac9a0bdb9b3bcbac3a1d7b19eb8a6a5c49fc79ca3c1ceccd4d1cfcbc6c5be9ac0bf2b1128028e27892263,
  0x93243ed9019603324d6f1914750100c0c3a1bfcbcdd0cfd1d4ccced3d74b494a992200d4d7a8a9a29ca3bc9ebab8cab3bbb5a4c79f9aa6c1bec9b6d3ac9db79b,
  0xc39dbfcbcdd0ccced4cfd1d3d7373635871400b59ebab8bc9fcab3bbc9d2c8c7bea7b6a99aa3a2c19c9db7aeaac3a1d7d4d3d5acd6a09badc4c2412280894092,
  0xce171819770600b2c3b0a0bdbab99eb8a6a5b7b5d7c9c7a19fbcc1b1a9a3be9ccaac9baa9aa4a2c49d0257792b118e06634122800148e2921f4c1253140100c0,
  0x200bec1b59d9fc7afcac4a2a49aaa9bb1b29ca0a5a6b89ea9adc9d7c3b0b9112b027901452a446a637b411f0653141b830100c0c39bbfcbcdd0d3d4d7cfd1cc,
  0xc39abfcbcdd0d3d4d7cfd1ccce0b0c0d680b00b8a6b09aa5a3c49ea09cb2bbcab6c79f9db5c1be4563584129027b3d31830200b1caafc79f9db5c1be411f1b83,
  0xc8e7a22298041630b055f591b0c00b5a69fbcb8c49ebab99aa4d3abb6c7a0bdc1bed7cac99db79baeaac3a10145020b5c418a22058c5f0f319548346f0c00c0,
  0xcab39aa3a29cb2ada9a0d7a89db79baeaac3a1c9b6050b2956590f28244e6be309e46f301100afcabec1a39a9cc7a49d9fc4a5a6b89ea1b5b7bca0b0b2b9babd,
  0xf04552c6f52090400d7a7a9a39c9baa9aa4a2c39dc9af17044e521a04009cb2a9a0bdaeada1c9afd7a89baa9aa4a2c39d6b721a09521700b0a59ec7c1bed3ab,
  0xabd3b4b7aea19baa9aa4a2c39dd7a80f2e6f52090900c7b2c4a0bdbab9c1d3ab9cb0a5a3be9ec9b4b7aea19baa9aa4a2c39dd7a8010c53700b05225f117a458c,
  0x9eb99cb2b09db7aac4a0bd9baeadc1a1044d5129147a704522710400a4a29db79baeaabdbaa19aa5a3c19eb99cb2b0c4a001041453700b22098c5645297a0400,
  0xb7aea1aa9aa4a29dd7b3d3a79cb29bada9c3a06f5227036b0400a1c4b9ba9ebda0c1b5b79dbc9fa2a49aaa9ba5a6b8040b635341148002228e0200a9a39aa4a2,
  0x206db540900a6b0a59aa3a29cb2ada9a0bdb9c49ebab8d3b4ac9fbc9db7b5c3c7a19baec1bed7cac9020601635841294d6a458e2280882e0415168176480400,
  0x9cb2b0a0bdaeadbcbac4a19eb8a5d3b4acc79fa6c1be9baa9aa4a2c39dd7cac9010206040b4d51297a4571228a41612e09121665520a0100c79b9aa2c1be040b,
  0xa1a2c7049e9aa5c1beca01ab9cb29bada9c4a0614156295114825e2205715464450e6c050001020400c0c39ebfcbcdd0d3d4d7cfd1ccce393a3b910200a9a3b9,
  0xa5c1be0538e1640500a6a2c4a9ad9bb2a3a59ab09cc1b9bda004b3d3b19fbc9ebab8c3a1562905066c458c4f612a2520890500a3b0b8aabcb79db5a6a49fbdae,
  0xc7be9ec2c1d5b481891a1c383b86902f0b00b8a5c704a09eb9c19baaa2bebbcab6099db59aa6a4c49f45d8e1608f503d315e0a00050b0900d7cac901c7049e9a,
  0xd5a8d2c8c7bec1d69c9aa3c4c2d7d4d30b252398e2260c5d08675a0d0800b3c9d3afc7a19db7c1be23251a1c850c00b7b59fbcbab8c3a1afcac9d7d4d39dd2c8,
  0xedb4c740244790800c1c2a0bec7c8d2c9cad7c4b29cd6bbd5a1c3b9ba9ebdb3d3b8bc9fb1081e209321028b8838258d3e7c4544960200c9a1b39db5a6a4c39f,
  0x9fbc9ebab89db79baeaac3a1d7ac418806db504c7874290279573007896f150a000409c4aba99aa3a2c79badc1be01d7cac99eb99cb2b0c3a04578294f060a38,
  0xa1d7ac38dbdc4c50dd2dde5e53dfe00a0b1a23896f150a00b9b2a09cb09aa5a3c39ed305a77957030b00a9a2a404c7adc1be01b9b2a09cb09aa5a3c9b6d305a8,
  0x9fbc9ebab89db79baeaac3a1d3ac380a0e4f537329142d227885806e0b481d896f130a00a9a39cbeca01b4b5a6099aa4a2c4afc9b39fbc9ebab89db79baeaac3,
  0x9e0c600c000e9dbea2a49aaa9b0c500e000ad80e000a9ebea3a59ab09c0c550d000ae10c00aba9a3099aa4a208bdadc401b404b99cb2b0a0c7beb5c1cac9d7af,
  0xa3c49cc1d701abb7aea19baa9aa4a2c39dd305a8141b344f066e0b106f52070600c90c0db19aa6a59fbc9ebab8c3a1d305a80b1e6289070b000a9fbea5a69ab8,
  0xa4a2c49d049fbc9ebab8c1d701aba8d305a7a0bd9baeadc3a1065e5341880b100f0703720300af0e0dc99dc3a2a49aaa9b9ca3a94e521a0f000dafcac90e09a9,
  0x9ea0040ac78f030009010d0b02020009290b0003a0c1b0b29cb99e0478090009a1c4adae9bbda0087308000622090003a1c1b9ba9ebda0048c0600b5a609aa9a,
  0xa80605d3070300d70108ab0410030300bb0c03c9a0c3b0b29cb99e02a1b8babc9f89793c0300029cb2ada9a09db79baeaac3a1c90e03b66b6f30040003bec1b9,
  0x402ab0801d7100100039ec3a3a59ab09c02570200030f040003
]
private def cert20 : Certificate := ⟨8, 8, 255, 63, 88, 61, [0x859842c4214c10a5082d041582096104a, 0x9f684fa427bc1220090d04850241a10b5, 0xb4705a202d0214650a318518428ac1455, 0xc150607c303c172e0b9505c7c2e3c1694, 0xd25063c831e018ee0c7186388305c182c, 0xddb86b9035c41ad70d6b0697434ae1a51, 0x1011076343b0e1d810ebd06f1437861bb8, 0x11290827c413a20901047880d4405e2029, 0x12c2890b0484c2420120c8899444be2259, 0x17d28be645f302f9617c9896604b24258c, 0x18338c19860c8306118190beac5f542fa8, 0x18c90c5d86220310f18868c42861dc30dd, 0x1a538d27c692c327618ff0c660632e3195, 0x1ad08d6806b3c35621a7d0d3e469ee34f4, 0x1cf08e46c6f5c37641ba98dc286e123707, 0x1ecb8f65079c83cdc1d968ec7073c839e3, 0x201f9005080183ea71ef20f78c7b343d99, 0x215a103d0815640aa20541022c80844041, 0x240b91acc8d56454622761139086fe42bc, 0x69bdb4de9a6f2d37869bbb4dd9a6ea481f, 0x69c1b4e09a702d38069bfb4df9a6fad37c, 0x69c5b4e29a712d38869c3b4e19a70ad384, 0x69c9b4e49a722d39069c7b4e39a71ad38c, 0x69f934fc5a7e0d39869cbb4e59a72ad394, 0x6a07b5039a81ad40c69fb34fd5a7e8d3f3, 0x6a0cb505da82cd4156a09b5049a822d410, 0x9ec3b5081a83ed41e6a0eb5071a836d41a, 0x9edacf6ce7b613dae9ed5cf6a67b153d88, 0x9f1a4f8ce7c633ded], c_20_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close20 : Refutes (746529, 1566128, []) :=
  check_sound (c := cert20) (by decide +kernel)
private def c_21_0 : List Nat := [
  0xb094333472c200ad8db0a4a3b67a05c1607a00c0c6c100c0adacc5c000c0acadc4c000c0a9a8c3c000c0a8a9c2c000c0a4a3c1c000a3a4c0c000b0a4a3c97a7a,
  0x858b00aba8b2afaca7a2a14042854900b0a4a3aba8b2afaca7a2a18b47498a4700ada9b4b095a6a0aba8b2afaca7a2a14a483f8a753b404285c300b2acb4afad,
  0xafac909c8f7019061855c2c4009993959c94a698b8b766701b70008db4afad929e909c8f0511c9c259558bc300a1a2a7adafb4a9ab95b0a0a6c3473b49754143,
  0x8ec15ebebd51563c224c2200929e8fa99862581dbe00b092c15e5e00b08ec1cc4f6200908e9599934b62bdbebf4b00b4a9b2aba8b090c141405dc500b4ad8db2,
  0x1859c21200a4a397ad929e8f8d9a93a6af91a7a2a1b4a9b2aba8b0967ac16062b7b826b9babbbc22154ac9c2590669090b884544773c009c929e8fa0a89b9099,
  0xc9cb2200b4adb2afac1918cb1300a3a4b0aba9a2a1aeaaa7a5b39bb593a697b4ad8db2afac929e8fc362c160b87ab7b9babbbc3c2622238a8c12246b131906,
  0xc11d1c4f2300909c8fbd511500929e908fb4afadb3a0aeaaa797a99b959c94b08ea898c5c158545b1543873e8c14236c4f1c1400b2acb4afadb08fc133345b24,
  0xa998998e909caba8a0969a93929e8fa691b2b49fb0a4a37ac3c160b7b8b9babbbcc4c54b1213222414151d234d4f5357253d695909393a891200a9a898b08e,
  0xa0a79c98a990998e929e8faba8969a93a691b2b49fb0a4a3c1575360c5423d801d324d4f625925136909393a891300af8d998e909c8fa698b8b770064e551b3c,
  0x1300a4a39ca098a8b090998e929e8fb4aba9b29faf8d969a93127ac160b7b8b9babbbc3cc54b151358545b143f1c31c96a4c675926390669060013231300afac,
  0x22144e5513821b1526287e0600b0a4a37fcc1500929e8fa79cb2acb4afadb0958b591314804243751400b4a9b2aba8b0954140751400b4a9b2aba8b094323172,
  0xab47484a8a1c00aba9afadb4a7a2a1a6a041433f85473b1500c1121200b4adb2afac1110121300c0c81200a1a2a7adafb4a9ab98a68f9c908e998d12060511c9,
  0xa3a4b0a8abb2a9b4a1a2a71d823231831d00b2acb4afadb0a4a33334831d00c0c71c008f9e929c905559151500a3a4b0a0a6151c3b49861500a1a2a7adafb4a9,
  0x909c8f1d2a41433a80893139532100a698b0a4a3aba8b2afaca7a2a11d211b7f25277e1b00a9b4ada698b0a4a3afacb2aba8a7a2a12621287e1b833331822100,
  0x536f18692a393a8914008e99afac969a93a69594b4b0a4a39fb29d909c8f1b06134e1d121c1418692a216f3089392e5314009da6a9afadb4a7b0a4a3aba8b29f,
  0x8f1234325a130006cf120006a2a1ce0600a1a2cd06008dad0613121505140500998ead908f959c94afac969a93a69db2b49fb0a4a306121c131d1b4e143334c2,
  0x9f909c8f05131b125fb8146f19692a18403681883337521300a7908fafacb2aba8b09c1413125c514231811800aba9b4afada7901241435c1400afadb4aba9a7,
  0x125fb81361b601150273b71a6829657014540d89382d811800a1a2a7908e959993a68d05125fb61b134e660213009594b4ad969a93a69da8abb0a7a2a1b2acaf,
  0xb3b0a4a39f9db191909c8f05125f61b6b7b801131502731a656829182f89382d0c530500999598939a96a6948daaaeb5a1a2a7a5908fb391a4a39fb19db09c05,
  0x7646780c00afadb4aba9b58eaeaaa7b3980e151b34325084200e00b4afadb2aba8aeaaa7c1110e610e00b0997ccc1200a2a1aeaaa7a68db594989599969a93a5,
  0x7bd817030c1310150a1b894e69350c00adb391ae05960a0d760a0013d7130013a4a3d6130013a3a4d5130013a2a1d41300a1a2d31300b191ae05b2afacb5960c,
  0x34325084200e00afadb4aba9aeaaa7110f611200b090c15d0d0095949c8fb1aeaaa705b4aba9a88db2afacb0a4a390998e969a93a69f866e53c11cc9ca120e07,
  0x1b2a690300b1aeaaa705b4aba9a88db2afacb0a4a3a69d969a93c11c07c97bd8170313100a15891d1b2a690300b090afadb4aba9b58eaeaaa7b3980e5d12151b,
  0xa98db4afadb0a4a3a69d969a93087bd8170413110a15891d1b2a69070095b3aeaaa705b4aba98db2afacb0a4a3a69d969a93c10375087bd8170413100a15891d,
  0x15110f18190006d11800a69d969a931d1b2a691300a2a1aeaaa58dafadb4aba9a70594797b010a153432711000afadb4aba9a7a2a1110f5f0a00b3aeaaa705ab,
  0xb19db59a1b34322e84202d7d0700909505b2a8b0a4a3afadb4aba9035d077510d21619891a15110f180300b49d969a931b30691a0005b2a8afadb4aba9d21613,
  0xadaf99b0950c0d03647c07151b343284711f17506b08030005120f10d20700050d0c0e030715100fd20300afadb4aba9110f180f00afadb4aba9b2aeaaa7b398,
  0x95059399acafb28da68e90a3a4b0030c07c1604db6027042636d1e0300b4ad90998e05959c94b2afac151b344e6d420c008db393b58ea9abb498b19405a7aaae,
  0x940595b4a98d969a93909c8fafab9da7a2a107151b4e03546f42406d7417041369512c2b88080094958f9c90b38daeaaa70503546f120f08d27b070098ad949c,
  0x2c2b88060006d0040003040300a1a2a79fabaf8f9c90939a968da9b4940595a8b2acb08e996f5407151b4e088133316d71170413695137368804008e99acb2a8,
  0xa205a7aaaea58d047b79120a010100998e030595909c8facafadb2a8b4aba9b094d20f151b4e144143046d513334061617720400969a93afab9da7a2a11b1369,
  0x706a602020006b607000106a3a4b060060001c1060001b4afad0305959c94150624436d0400aba9b4afad03a70595040106414374010090998e154e1b0600a1,
  0x40001910402af0b0200070314020001939a96026901000501080100b2acb4afadb08ec127284f080008939995056305000703adafb44308000206700700048d,
  0x20301a8abb24401000304a3a4b0890300019f0703b43a03000204a1a2a788020001910604a609
]
private def cert21 : Certificate := ⟨8, 8, 255, 63, 126, 56, [0x12ec8975c4baa25d312e7897384b9825cb, 0x135809ab04d54267d133d899e44cee2670, 0x13c609e204f0c276813b209d844ec026b2, 0x13df09ef04f7027b413d989ec44f60278e, 0x14198a0c4505a282b14098a024501027bf, 0x143b8a1d850ea287414390a1b850d22868, 0x14640a318518428bd14558a2a4514a28a3, 0x147b8a38051be28de146a0a348519628c9, 0x14aa0a548526a293114978a3fc51fa28f9, 0x6801b3ff99fbecfdd67ee33f6852b42958, 0x680cb4061a02cd00c680534025a010d007, 0x6847b4219a100d04f6823340ada044d01b, 0x686134301a176d0ba685cb42dda16cd097, 0x687434399a1cad0e46871b437da1b4d0c3, 0x68a63451da28ad12b689134431a20ed0fe, 0x691fb4841a40ed1f168e8345cda2d6d162, 0x6985b4b91a5b8d2d3694834a21a4fed248, 0x69fd34fe5a7f0d3f7699fb4cdda65cd314, 0x6a0135005a800d3ff69ff34ff5a7f8d3fb, 0x6a0535025a810d4076a0335015a808d403, 0x6a09b5049a822d4106a07b5039a81ad40c, 0x6a0db5069a832d4186a0bb5059a82ad414, 0x9f5ccfa5e7cead4206a0fb5079a83ad41c, 0x9f6ecfb227d8d3ec59f61cfb027d7b3eba, 0x9f77cfbba7ddb3eeb9f744fb967dc53ee0, 0x9f824fc0e7e053eff9f79cfbca7de33ef0, 0x9f974fcb67e553f279f924fc867e0d3f05], c_21_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close21 : Refutes (746529, 1041840, []) :=
  check_sound (c := cert21) (by decide +kernel)
private def c_22_0 : List Nat := [
  0xc0cababb1b1d8f901f1b00c7c4c16a0b0b0009d26a0009bdbcd1090009bcbdd0090009b9b8cf0900b8b9ce0900c1c4c7b7b8bcb9bdbfc0cababb07096b6a0b07,
  0x1d447c2a2c00c1c4c7b7b9bdb8bcbfc0cababb2a2c94952e2a00c3c4c1a3c7a2c6a8bbbacac0bfbdb9b70b071b4c1f4d05760d0f851d00c1c4c7b7b9bdb8bcbf,
  0x393b9e9f3d3900ada3c3a4c4b2abafa80b072a4454226b741b8f00c3c1c4a4c7a2c6a9bbbacac0bfbdb9b72a070b542e55057d0d0f856b00a4ada3aab1a9071b,
  0x494c44394d1e8e89241d00a3c7a2c6a8bbbacac0bfbdb9b7074d05760d0f854d00aab1a9abafa8c3a62c0b077c748f39643b00c1c4c7b7b9bdb8bcbfc0cababb,
  0xc0bfbdb9b70755057d0d0f855500c3a60b07394d644d00c4c1a6c7a2c6abbbbacac0bfbdb9b707393d6505820d0f854d00a6c3a4a3c5c2c1afc9adc8b21d0b07,
  0xb1c9adc8aec3a53b6b1d2c0b07938955155b5500b1c9adc2ae9389125500a5c3a4c5c2c1b1c9adc8ae3b6b1d2c0b075154552d9389155400a4c7a2c6a9bbbaca,
  0xb7b9bdb8bcbfc0cababb3e3fa0a1403e00a4a3a9ada8c0a2416c020200c3a6b2c9afc8bfbea9a8a4ada3c0a2543b4d6b1d2c0b07476455242b8e1c6c41025500,
  0xb6c8b03e8e9d1a3f00c2b4c8aec3a50b0731155b2400bfbeafb2a5b1a4a7b6a6c2b4c8b3c9b555543b4d6b1d2c0b072b021c8e21245061313e29970200c1c4c7,
  0x5810d0f850500bbbacac0bfbdb9b73536992400c3a5bbbacac0bfbcb8b70b075b3536981d00b1c9adc8aea7b5a5072c3b6b1d4d550293891524583f0200afc9,
  0x2051d006a050500bebfc8cbcccd080500c7c1a5b1a4a9ada8c4aec3a3070b021d053824512a711b134c0200a5c1c4c7a2c6aabbbacac0bfbdb9b7071d38245c,
  0xc6af4a39452a383224928c231e8d3f00adb6a6afc902a4c5c2c11da7c3a3c4b04944392a624a563e0a684c183b00c1c4c7b7b8bcbfc0cababb35362498382c00,
  0xc3afc6adc5c2c1454a2a393f404d2e8c881e3f00a4ada6afa3c4b2454a224d00a5a4aab1a9c1a2507909d403400009d30900ada4a3a602c4b4b1c3c7b2c5c2c1,
  0xadc31dc1c7b1c6542a5524922e4087132400ae1dc6adc7c4c12a381440882e550002a4c9a9c8c51da2a8c7aec6aa3b567e0604761424815400a4a6a31d02c7c4,
  0xbfbec3a8a3c4acc0b0bca73b3f240d70732a3956620a080f754b0c17670c00aec4b0a7b5a51318570f00c1c4c7b7b9bdb8bcbfc0cababb0d0f8485100d00aec4,
  0xc12a2c3832922310308a8b1e1000a5c1c7c4bdb9bbb4bcb8b7c0b2a4ada3aab1a9bfa232382a2c7b51992f9e204178011000a9adabafc9a402b6a6c5c2c11dc8,
  0xa51d02c4c1c6c7b4c0b2a4ada3aab1a9bfa22c0c1b1c454a2a517b10404d2e92332330204178010c00bcbdafc5c2c18a8b1e2300c4c6b1c7b2c0b4bcbdafc5c2,
  0xc8a2a5b102a4ada32c0c6f43042381063b511b2a4504001dc2c5c4c1c3a5c8a2aab1a902a4ada3c7aec6a80c430a6f042c385b067b2a451b14762300c8bea6af,
  0x770600ada6afa5a4c6b1c5c2c11dc4b4c902a3c8bfbe042c1b454a2a51922d40320c4e1c100c00c5c2c11dc8bfbea4bca6c0b20a085363200c00a9a8c51dc6aa,
  0x1da8ada9a3a4426d2309d42400a4a3a9ada8c1a2426d032300c6b1c5c2c11dc3adc4ae0c06042c922d408713100002a4a3a9adc8a2c9a8453f2a4e4470060d,
  0xc11da2afc3a3c4b4c2b2c8bfbec902a604102b0c0613242d7a9111416c0d03474c322108660d00aec3afa8c8bfbec4b4c2b2c9ab0613240475720d0e3221830d,
  0xb3042c0c06102b0d402d7a9111416c861f0e0a03757201215860290c001dafc3a3b5a5b2c8bfbec2b3a7b6a640474c57210826600e00c5aabdb1c0aea4a9ada8,
  0x402d0614886e2b0386757211214f7f66486001390d0d00a7b6a6afa3c8b061491a0d00beaab1c0aea4a3a9bdadc7c4c5c11dc3abafa8bfa2c2b2b5a5a7b6a6c8,
  0x1b0e4b5a110900c4c702abafa8c11da20c3840090d1b4d72d4030900c4c5c7c6a9c8bec11dbdadc3aba8c0aec2b2a5b1a4bcaac902afa3a7b6a6bfa20a040c38,
  0xb5b3c1c4c71dc2b6a6c902a7c8bfbe0c38400457262c5b090f62690d080d00bca5b4c0aea6afa35a3011460d00c1c4c71da6af02a3bca5c0ae0c38400409474d,
  0xbca5c0b4620f6908635a300f00b5b6afc3a6c5c2c1a7b0adc9a3c8b3caaea5b1a45962396149646a0a691a434e2916510f00a7b5a5b1a4c4b35750270e00c3a5,
  0x2d454a064e331c1e8b86200600c1c4c71da7b5a5c2b3a4ada3020c38400457260d454d0e070700b7b8bcbfc0cababba5c30f075b3536980700b6c9a7c8bfbea6,
  0xbfa2b5a5afa302a7b6a62c040c38402d07061b14886e2b038680114f7f0158493e39620300c41da4a6c902a3c7b4c8bfbec5c2c1afbdadc0b2070a09040c3840,
  0x93a349a517b17256c46010100c5c2c1c9a66a0b0a66090003a5b5a702590700042a060003a4b1a502520400c4c5c2c7c6a9a8c8bec11dbdadc3c0aeb1a4bcaa,
  0x520900c5c1c3b5c2b2b4a4ada3b6c8aec7b0c6af3e053c3140964d2134439c15198d0b00c3a7bec8b4bcb6a5a4aab1b0c0b3a9ada8a6afa3bfa22a3e9b5f394a,
  0xb3c5c1c2aeaab1a9593e52055d010b0948393d229c40283712237a0100b5b6afc9a6c3c8bfbea7b0adbca3c0b3c4aea5b1a40957624a663e68086717414b2513,
  0xb01b44058727010a084b67170100a3b0c606ad0203c7c4c5c2c11dc8bfbea4bca7c00704b31b441f1888012e0a085367250500a4b5a7c9a5a6afa3c4b2c6b6c7,
  0x1201000b1d400d000b240c00c40704b30201c30509b6274d9b0b000639090001a3afa6024a0600073e0500a4c306adc404b30203c5c2c11dc8bfbea3bca7c007,
  0x25e010001b20406c020010001b30407c025030002a4010bbc530100011dc1c2c50a01000102bebfc808020009a6b6a70561020003a5c90102a3c20c0dae5d4e,
  0x301a6b6a7
]
private def cert22 : Certificate := ⟨8, 8, 255, 63, 103, 57, [0x135589a8c4bb225d812eb097484ba225d0, 0x13c609e244f0e277f13b509ac04d5c26ad, 0x14078a02c4fc827e213f089f784fb827da, 0x14370a0c4505e282e14160a09050262812, 0x14450a21c510a2883143b0a1d450e42870, 0x14610a2f4515228a714530a2905138288b, 0x147e8a3ec51f428f014650a324518c28c4, 0x14ac0a5545296293514998a4c852602928, 0x67f2b3f8d9fc4cfd667eab3f519fa4cfd1, 0x68043401da004cfff67fe33fd59fcecfe6, 0x681f340eda05ed02c6814b4089a018d00b, 0x682cb415da0acd053682834135a08cd03f, 0x683f341dda0ded06c6834b4189a0b6d05a, 0x6858b42c1a15ed0ae6856b421da10cd084, 0x6871b4379a1b6d0d86861b4309a17ed0b2, 0x6894b4489a216d10868743439da1cad0e4, 0x68d6b46a9a348d16368b13452da290d12c, 0x69043481da3e0d1ed68f534791a3c6d1b0, 0x6969b4b45a596d280693fb4931a492d240, 0x699734c31a616d309698334c0da5f8d2d4, 0x69feb4ff1a7f6d3fa69fcb4fe1a7eed32f, 0x6a02b5011a806d4026a00b5001a7fed3fe, 0x6a06b5031a816d40a6a04b5021a80ed406, 0x6a0b35055a828d4136a0935045a820d40e, 0x6a0f35075a838d41b6a0d35065a830d417, 0x9f64cfb1a7d8737bb9bdd4dec5a840d41f, 0x9f684fb3a7d9b3ecc], c_22_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close22 : Refutes (483585, 1560480, []) :=
  check_sound (c := cert22) (by decide +kernel)
private def c_23_0 : List Nat := [
  0x8785a1802d32032f28442800b2a9a3aca7a69f81a1a0b8b0ae7775323200b8aeb0b2a982a3aca7a69f7ba1a0b489cc34057a4f07d400809d7e98969f8260bcd3,
  0x8aa581ab921128521b41410090927e968785a180a87d7b84a29fb7b4b15f1a1d2244410a4100b2a9a3aca7a69f7da1a0b8b0ae5f5d215f00ab889cb4977e967b,
  0x2b008298a87e7b85a29fb689cc6446080800999b7f8cab809daa8db9827c8fa5a4ba690c7010567000ab8d7e987c8f8ba582babbd3cc11415341008d7d937c8e,
  0x9687807c8b7b8583a57eab8dcc43082b453b1108007e9896809d7f9b99a582ab95babbd3d44162692470777700082b7700b4b1b8b7b5b2a9a79f7ea3a12a2b67,
  0xba0b1068080095997d918684a57fab90b4927b8785809d7e9896a182b389bb08bcd52449401b5f1a1d44610606009687807c8b7b8583a57eab8d453b11d5009f,
  0x7e98a29fbabbd37706d508347a3644381f205d182b6406008cab8d7f997b8786a580ba0c11494400b9827c8fa5a4ab8d0870561108008caa8d809d7f9b99a482,
  0x83a4aa95809d7e98969f820b3a3423602300b97c83a48cab8d7f997b8786a5803f0c11493400b8aeb2a9a3b7b17c8a7b8483a5b0b494aca7a67da1a0ab90a882,
  0xa0b3f3e0c12490b008c987c8f8ba582abb095aca7a1ada8a69f7ea2a0b7b4b10c53242565662a23007f997b8786a480aa8dbabbd32334481010008c7c8b7b85,
  0x7e85a2b2a9a79f7ba3a1b7b4b1ccba0610d441626923240b2b0946510a0600aca7a1ada8a69fa2b7b4b1aab9af7c83a4a0ab8cb08d7f997b8786a5804f50474c,
  0x8d6253110b007c8f8e819e7f9b9aa582ab8c556c0c0800ada8a2aca7a69f82a1a0b6b3b7b4b1babbd306797835360806009896809d7f9b99a582ab95b8b0aea8,
  0x8c7c8b7b8583a5abb095aca7a1ada8a69f7ea2a0b7b4b10c3b242565662a25009cab92b7b4b1a8817d93a29f2d1b325f33225c1000809d967e987c8f8ba582ab,
  0x97ada8a69f7ea2a0ba080b2a286923246b2b276623007c8a7b84837d809d99a5ab95819e7f9b9a82b097ada8a69f7ea2a00bba084438106925246b2b27662a00,
  0x7371302f00b7b1ada881a29d7e9896a582b4b09caca7a69f80a1a032337627622f2e712a00b097ada8a69f7ea2a02b27662700809d99a5ab95819e7f9b9a82b0,
  0x823bc432a012e626927256b2300b7b4b1ada6a88096a29f9c819e8f8ea0827c8b7b8583a57eb08d2f3172632e2b543b122e00b2a9a3aca7a69f80a1a0b8b0ae,
  0x878580ab8c7c8a7b8483a57dada8a6a2a0b8b0aeb490b2a9a79f7ea3a1ba49450c2b38665f291a671a007b87859fab887e9896809d99a5819e7f9b9aa082babb,
  0x9a7d9391a581ab8cba525b0c2e008789b7b1a88096a29f7c8b85837eab8c7d917b8684a57fb49206babbbc43c904cacb1a2f31632b3b0c405f1d29007f998696,
  0x62e0744383100abb8b0aeb2a9a79f7ba3a1b4890430095107310700b0b488ac82819ea1a00203743100aca7a1ada8a69f7ba2a0b7b4b14f500a30007c8e8a7f,
  0x9cb7b1b4ada881a2aca7a69f7ba1a0b0882d323303764f022000abb7b1b494ada8a69f7da2ac82809da1a0b0921e5f1d22205e6f1c1c007c8a7b8483a57d2329,
  0xae0623311e5f225e2111043042091100947f997b8786a580ab952306311e1129bad5491a2411008d938e817c8a7b8483a57dab89232906111c523820041100ab,
  0x6babb04011cbc2a040089b1b4b7a0a2819f88a6a8ad809d7f9b99a582ab95013233760604ba0b282769241c0094b7b4b1ada8a6a2a0ab89a97d7b84a39fb8b0,
  0xb0aeb2a9a3b7b1b488aca7a681a1a0ab97a87e7b85a29f11babb0430050902510a03751c0b26462b03007e967b87859f80bc431c0089b088050208020089ab88,
  0x93a29fb7b4b111ba5f225e1f08023001325c330100b1b4b7a0a2a6a8ad94b8b0aea97d7b84a39fab88ba115f225e1f082106090242d2cd01d1ced0cf020089b8,
  0xa7a69f7da1a0b7b4b111061f1e5e5d220300b0ab94ada8a69f7da2a0b7b4b11106ba082e1f1e5f5e220200ab9406ba03082e1e010100ada6a0b094ab88a8817d,
  0x304060b101869272b25665a19020006babb1ccbc9ca0600b49201babb5f04bc1a2f1d0400809d7f9b99a582ab95030201ba0b10691a240400b0ab94ada8a2ac,
  0x2390400030201bf03000102be030001bd02007c8a837d917b8684a57fab8cba010238400c0100ab809d9b99a582ada8a69f7ea27f9a7d9391a081b0900201ba,
  0xaeb2a7a1a9a3b7b4b1017c83a8027f7b86a29fb58c30093d514b0a3c4a0f0800030604c10300030406c00300017d9f83847b8a7c02370600017e9f83857b8b7c,
  0xe131658120d6a0d007c8a837d917b8684a5b48cb2a9a3aca7a69f7fa1a0b8b0ae0838400b0e6e6d2c0c00b2a9a3aca7a6019f7ca1a0b8b0ae5957150b00b8b0,
  0x96a582b089c2c3c4c5c6c70d3009c83d15522d2662050705008a837d918684ab04957e967b8785a5b7b4b1ada8a6019f7ca28db08cac807f99a1a0384024450b,
  0xc0505008db59fa2877b8002a8837c01b1b4b7a3a9a1a7b2aeb0b80d0530093d514e0a3c4d14050003a901027b83a39fb8ae7d937c8e8a819cab0497809d7e98,
  0x80a585877b967e04450200b0ae03b2a9a7a3a1ab060594b4b1047e988f8ba582a801027c7b83a29fb8b7b5300809c23d511e0a533c17010005900406ab180400,
  0x3048d0102b4130100010b0400017ea583857b8b7c043b010003022f030002920605ab1b030001
]
private def cert23 : Certificate := ⟨8, 8, 255, 63, 87, 48, [0x858842bc215c10ab08530415020a0104b, 0xa2a84fa027ce13e309ef04f7424341216, 0xb8f85a4c2d1c168a0a300517c28b61456, 0xc76063a031c618280c120607c2e501724, 0xde086ef437701adc0d6b86b5834ae1a53, 0x112d88264412a20901015876303b0e1d83, 0x17cc8be4c4b24259112c7090984844225f, 0x18338c1106072303318190beac5f542fa5, 0x18cb8c64c62ec311018860c42861bc30dd, 0x1a4b8d25864ee327619028c7fc63fc3198, 0x1c858e4286f80370a1b828d68469f4349c, 0x1eca0f36479a83cd31d8e0e79073be3910, 0x202090024800840031f538f78c7b343d96, 0x21c890e0c856242ab205590298811e4042, 0x240711aa08d4646a222a51138489b844db, 0x69bd34de5a6f0d37769bb34dd49028480f, 0x69c134e05a700d37f69bf34df5a6f8d37b, 0x69c534e25a710d38769c334e15a708d383, 0x69c934e45a720d38f69c734e35a718d38b, 0x69f8b4fc1a730d39769cb34e55a728d393, 0x6a0735035a818d3f669fab4fd1a7e6d3f2, 0x6a0b35055a828d4136a0935045a820d40f, 0x6a0fb5075a838d41b6a0d35065a830d417, 0x9ef14f7827bbb3ddb9ede4f6ea7b72d420, 0x9ef9cf7c67bdd3deb9ef54f7a27bcf3de5, 0x9f36cf9ae7cd13e649f31cf91e7c8b3e42, 0x27ce53e70], c_23_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close23 : Refutes (483585, 1046176, []) :=
  check_sound (c := cert23) (by decide +kernel)
private def c_24_0 : List Nat := [
  0xb100afb9b000afabaab8af00afaaabb7af00afa9a8b6af00afa8a9b5af00afa6a5b4af00afa5a6b3af00afa2a1b2af00afa1a2b1af00af9d9cb0af009c9dafaf,
  0x61cf6100619b9ace6100619a9bcd6100619998cc61009899cb61008a928b85864461b203b14400b1e0b100a083b2e1030300b1dfb200b19b98deb100989bdd,
  0xb600a38361b3b4c104b500b4c0b400b49f9ebfb400b49e9fbeb400b49a99bdb400999abcb400b3dcb300b39b99dbb300b39a9bdab300b39998d9b300989ad8b3,
  0xb89c9dc4b800b89a99c3b800999ac2b8009e8b61b5b6d765b700b6d6b600b69d9cd5b600b69c9dd4b600b69b9ad3b600b69a98d2b600b6999bd1b6009899d0,
  0x9f9a9e9998a8a5a326542d207f7e37b800a3a6a90cb80c00a3a5a80bb80b00b8cab800b8a2a1c9b800b8a1a2c8b800b89f9ec7b800b89e9fc6b800b89d9cc5b8,
  0x5900a8a3a59f9a98a49b999c8f35167a701255009998969e868e8594ac8897a191a2938790844479b74b4e0b0cb83d4a2759551a213f4a00948897879c95a193,
  0x83a79b9a9f8baaa1a005016d660eb900aa8f55185500858e879084a59c95a1939e99983d40312d207eb700a3a89a9fa59c8faaa1a09e99984a357a5516121c6e,
  0xa1934b44bc264f5ab95440562054008790849c95a1939e999854402d207ebd009686889787a5954c54315400869f85848a8e899e99984f3d5d0bb95abc00a89c,
  0x9e8709560bbf00a0a1aa09be0900bee8be00be9d9ce7be00be9c9de6be00be9b98e5be00be9a99e4be00be999ae3be00989be2be009f94869688999890849e87,
  0x9e86858e849caa8fa79aa49b99a8a5a3444bbd794e0bb83d121871701e1800869688a9a6a39f9a98948c9089a595a1934b44367a55bc26bd0b545f3120bfbd00,
  0x99980ab2b103b5653d717a41322e217e7900a69f9a9d8f9e98a49b99aba2a03d177a136e701d7100a8a5a9a6a3ac860a093536523d00a0a2ab0abe0a00889698,
  0x4e0c474d274700a8a39f9a988c9089a595a1934435557ab7090bbc545f3120bf5500858e849e8b44180a61b579b6d73e657118008b9f9a879084a69d95a2939e,
  0xb71800a3a5aaa0a7928c9089a89c95a1939f9a98444a357a59b70b18bc2b54735f242d207f180018554718008b9e4761b5b6d76547009e9285889686a294444b,
  0xba3100a3a8a0aa9a9ba7a59ca1959e99981833357c312d2f7e2400a3a8a0aa9a9ba7a1a59c8f9e99981833357c1416126e1600a8a5a39f9a98444a591835097a,
  0x2d2f7f7e372400a5a387848c90899e999dabaaa1a0a7869f9a98a8831833351624405fb031090bbb5a0247080e516b051600a78ba49b99a8a5a3676c104700af,
  0x89a195a5939e87161833090b4550075d5f2f22561000989e9caa83a499a79b9aa8a5a3090b5a01076c6d100700a0aa9ba49ca1959f9a9e9998a8a5a31833167b,
  0x9e9da983a79b9a090b5ab002066d120018101000a3a5a8989a9f999e8f9ca19ba4a0aa33167b1014126e6f1e10008790842410401000a0aa9285a4868a8e8c90,
  0x16008a8e8c9089aaa0a19e87a8a5a3a49b999f9a989c93070b5d5f2b20562237757f1f1400999e9ca8839f9a98aba2a00b5ab031bb0701ad05126b0f07009899,
  0x9a9f8baba2a002066d660f1800a1ac1096948b928a9d83a28d9e999f9a98a9a6a316181e5a26782763020d6a6b110d00b0ae1e00ac860b0c521800ac86090a52,
  0x851e0a61b3b23eb4b1037165c1040400a1948896a9a3869f9a988a8e89a69d8f9e84a49b99aba2a04b264cb00b4e5a364f7a185e171342701d1e009da983a79b,
  0x8fa69d93a1898c97ac989a9f86a3a99e96889404794b26274cb00b4e5a364f7a181e7d602013173f701d0400a69d95a2939e9998322e217e1e0083a38b9e848e,
  0x5c1508601332450d00928b10a5ac8c8a8e89a6936222695e23130044040400869fa3a6a998999e8a928b85044662090b4e5a36b94f0400a0a2ab999ba4849087,
  0x800a499a79b9aa9a6a36c6d1111008bac8c10a2956869043014008b88979e87aaa1a010848a8ea28fab838c9089a69586928507622b140bb053563f0d1c043c,
  0x978696109208464c264b5320400d0c58281b3b08001086ac87a2955257300d009e99108b928aa1939daba2a09f9a98a983b00b5a07620d20140211080fad6b06,
  0x916464c04342b260d3d1173752925810400a8a5a3aaa1a0a7922c2b731100a492a8a3a5a79b9a9e99989c94722c287680250d00848e8591a594889e908793a1,
  0xa49b999f9a989c911c464c1a0d2a771b39708119090004030300898e8a84853a5bb203b10300044408008588968610aba2aaa0a1a792a49b99a89c949f9a9808,
  0x1100090a0a00090c0d00b0090900959d9a9ba798999ea3a6a908a203849087ac8fa0ab86105234154341093230367e7c2e0900a09285108886a1aa9496a8a5a3,
  0x9e480d00078a928b10621800170a0707009285108896860a0d04464c14170085a8a3a59f9a989e889c94aaa1a0a49b99482c28745825388214000d0a98999e5a,
  0x66d640f01009ca883a79b9a9f8aaaa1a001056d640e0100a99d110983170a9f9a98aba2a00602126b0f09001985040a9f490a00180da3a5a82c19000d85040a,
  0x902070d130300018f0803a21502001804100101008896ac8616014c52140c010099989ea8a5a385ac8b9da983a79b9a9f8aaba2a016b00b5a482c49016802,
  0x30117bf010002950108a23001000989908c026002
]
private def cert24 : Certificate := ⟨8, 8, 255, 63, 146, 51, [0x12ed097644bb025d712e90973c4b9825cb, 0x13c589e204f0e2766135809abc4d5826ab, 0x13f109f784fba27da13ec89f544fa8278c, 0x14368a1a05060282d14160a03850142805, 0x14430a20c5104287d143a0a1c850e2286e, 0x14610a304517a28bc14540a29051162889, 0x14a98a4d051fa28fc147c8a3e0518c28c5, 0x67f333f899faccfd567ea33f499fa22957, 0x681134031a016d0086803b400d9feacfe7, 0x68263411da08cd03f681f340e9a060d023, 0x683bb41c1a0c4d05b682d34159a0a8d04f, 0x6861b4309a164d0b16858342b5a10cd085, 0x6898344ada246d122687fb43a1a1ced0e3, 0x6906b4821a40ed16b68b43458da2c4d14c, 0x696934b29a510d285694034921a48ad210, 0x699734c31a616d30a696e34b65a5a8d2d3, 0x69fe34feda7f4d3f969fc34fdda668d32f, 0x6a023500da804d4016a0034ffda7fcd3fd, 0x6a063502da814d4096a043501da80cd405, 0x6a0a3504da824d4116a083503da81cd40d, 0x6a0e3506da834d4196a0c3505da82cd415, 0x9f694fb3e6f6937af6a103507da83cd41d, 0x9f754fb9e7dc93ee19f6f4fb6e7db13ed5, 0x9f7ecfbee7df13ef59f794fbbe7ddb3eec, 0x9f92cfc8e7e413f1c9f8ccfc5e7e293eff, 0x9fce4fd027e7f3f3c9f9ccfcda7e553f28, 0x9fdf4febe7f5b3faa9fd3cfe967f453f9f, 0xa025d012a809340469fe44ff1e7f893fc1, 0xa05e502ea816f40b5a059502be8159404d], c_24_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close24 : Refutes (483585, 1047712, []) :=
  check_sound (c := cert24) (by decide +kernel)
private def c_25_0 : List Nat := [
  0x8a98899291b38bc59a574d111100aeb08eadb4b6bbc2c3c5bcbdb8b94142438641008b9f899492ad8dd9534800aeb090adb4b6bbc2c3c5bcbdb8b94748498847,
  0x20009ea4958e8a99899391b38cb99b1cc95c501349008a99899391ad8cd44ed5d7d643008da7948a9991ada0b99e8ca4899593b38ec65d4e201c5c42009f948d,
  0x9f948d8a98899291ad8bb89a1120534a0c1100b9a247262020008ca493ada0899594b3c5b98eaba78fac8da9a8b290b8aadadbdc42d843c7495920603c7f833f,
  0xbbb6b4ad8cb0ae3a3b7d3a009f98928ba69db2908da794b8a3a4958eb99b8a99899391b3bdbcc5c3c2bbb6b4ad8cb0ae47534a113c68602e5913503a3b7d1100,
  0xb4ad8bb08fac8da9a8ae90bda24711d3d93c0c60686b2e3a5013297c7d2430357681281100a3c2a5aca9908da88ba19fb08fc3a232378271292900bdbcc5c3c2,
  0x8ca4899593ad8eb89b4a59122400958b9f899492b38eab8da9a7b29047605741117f1100c59aa79594a69d9cb2b88a99899391b3b99b8ea48cc3a0a3bca5bbb6,
  0xadaeb0c296c5bdbc8b9f899492b28d331e717655042b5629009ebda3bbb6b4adb0a8a18faec5c3c2bc968b9f899492b28d1d317670542d025628008a9892918b,
  0x3c247f5c411100c5b8a38eaba78fac8da9a8a69d99b290b99a8a98899291b38bbbb6b4ad8cb0ae483c2f7f833a6824d30d4d28297d2400a3c39ea8a18fbbb6b4,
  0x99b290bdbcc5c3c2bbb6b4ad8ab0aec6d94e3968181a6f2800aeb08dadb4b6bbbcbdc5c2c3b8b93c3e3d852400c5b9b8ab8da9a7b2908ca4899593b38e474811,
  0xa1aead1d36741d00b8b9c53a3920009f9498928bab8da9a7b290a495b38e9ab9a38a99899391ad8c471120574d247f415c280d2fd34e1100899391b9b88ca69d,
  0x8da5b99eaba6908ca4899593b28ea0bdaab48f8ba1aead20112f60845741341c795b1d282240741c00aba6908ca4899593ae8ebc97785a0528009ebda5b48f8b,
  0xa1b0ad1d7d1e38751d009f948d8a98899291b38bb99a574d0d29008a9d9c8fac8da9a8b390b99a6c840d28008a99899391ad8cd34e2200a3a7aca9a89f9492b3,
  0xbbc2c3c5bcbdb8b9444546873200b9b8bdbcc5c3c2bbb6b4ad8bb0ae221d441e2b2d761d008da89f8ba18a9c98b28fb89a72650c1e00bbb48cae9ec3a5b68f8b,
  0x8a98899291ad8bb8a21c5c411d572924d37f4a2543d82900aeb08badb4b6bbb8b9c5c2c3bcbd2b2d2a761d00c5b9b8111c2228291d2a1e321c00aeb08fadb4b6,
  0x7e050200b48991ad97bc968fac8a9d9cae90d35105026a02008ba19c98b28fc3c2c5bdbcbbb6b4ad8ab0ae1e651a186f1e009395a48c9f94b38eab8da9a7b290,
  0x2d95dc622c8cacdce48424d570fd00f00a4938ca68a9d998faca8b38b9f92b29bbd9a8995948eab8da9a7ae90bc97111c5c6941291e328428247f5602150f5e,
  0xa584d115724725667042c710400c3c2c5bdbcbbb6b4ad8ab0ae1a186f11009f948d8a98899291b38bc39a574d1010009f8bb39192988a8ead949589a78dbd9a,
  0x5d484257240f6f511061041f7f5f250507880200b5ba91b7aeb4bbadb6afb3c0899492c48a98b2b1c296c1bfbe8da88ba19fb08f02d94842c60f6f10616e1952,
  0x98899291ad8b1f12d34a0500b9b8bdbcc5c3c202bbb6b4ad89b0ae08090b6304008b9f92b38a91a0aba98da7899594b28eb8a2bcc297bbb6b4ad90b0ae02c6d9,
  0x2303864b140100b2919389998a04a6b3b9a2bca0ab8da9a790b48e8ca4aeadbda34741807a204f05072f27217e7b3108008da7899594ad8ed95d0700a0b89b8a,
  0xaca8948da9a7b30499b2a39593ab8ca6a490b9b8a28fa1c2a0bd0296bbb6b4ad8eb08a98899291ae8bbc9b835f47417a80204f05072f225977280125087674,
  0xa18a9c98ae8fbd02961d0124734180476b050714214b64030500b3b88995c29bbd0297bbb6b4ad8ab08eab8da9a7ae90bc9a070cd3244180866216066f7e0e07,
  0xae8fbca2055b200107086b476924801d7315406a64270900b89ac60c08008a98899291ad8bb89ed3224a1b07009fa88eab8da9a7b3ac9db2909bbca08992918b,
  0xabb29cac8fb8939589040124055b2007c6c7082e6b47806913cb09cc7bcf30d2d0d101009fa8a7a98dabb399a68eb2939589a48c049bbdaaac9d908ba18a9c98,
  0x899f8b045607008da89f8ba19c98b38f048a99899391b28cb99a1d01327366054f07c60d0100b8b9c511170500a3bcadaea48c8eb49bb990b3999d8aa6a7a98d,
  0x4a0b0008d30a00010708080009ab8da9a705a68a9d99b390048ca4899593b28e806941205b050001050500018bb2919289988a044c010007240900018db29294,
  0x2977e5e060200039a0107bc0e09000503030091890a97b408adac8a9d9cae90b90ba2bd0296098da88ba19fb38f51066d6a26037303000a8bad919289988a08,
  0x3000903d00300018ead949589a78d0a5d040001a30207b82e010008220200018eb2939589a48c045b0100039b0201bc140100aba9908da7899594ae8e09bd05,
  0x3020801cd0100040502ca02000108c80500040203ce
]
private def cert25 : Certificate := ⟨8, 8, 255, 63, 80, 68, [0x906842c4215610aa082b04140209e104b, 0x9f504f8c27c413de09ee8488024301217, 0xb4585a0428c2145b0a2d0515828aa13ed, 0xc0f860782e5617240b8f85c782d28168c, 0xc740639c31c618e20c15860a830481823, 0xd6d86b5c35ac1a5d0d2a86950349418ef, 0xde206f0c377a1bbc0ddc06b8c35c41adc, 0x104a8823c406a202c1011076343b081d7a, 0x12c78961448582423120c8899444b82252, 0x17d58bea85f4a2f9917cc0be505f262598, 0x18748c19c60cc306418310c18460663030, 0x18cc0c65c6326319218880c43c6216310a, 0x1ad00d58469f434f91a7a8d25c64e831fe, 0x1cef8e42c721437ac1b850dc246e0a35a1, 0x1eca8f65079a83b1c1d8d0e79073c639e1, 0x202110104807a40041ef18f7847b343d99, 0x240791a8c89b842ac2055902a8815040a6, 0x69be34deda6f4d37969bc34ddda6ecd375, 0x69c234e0da704d38169c034dfda6fcd37d, 0x69c634e2da714d38969c434e1da70cd385, 0x69ca34e4da724d39169c834e3da71cd38d, 0x69f9b4fc9a7e2d3f069cc34e5da72cd395, 0x6a083503da81cd40d6a0634fd9a7ead3f4, 0x6a0d35061a82ed4166a0ab504da824d411, 0x9eeb4f7567ba8d4206a0f35075a838d41b, 0x9ef04f77e7bbd3ddc9eedcf7667bb13dd7, 0x9f014f8027bfb3dfb9efc4f7da7bc73de2, 0x9f40cfa027cfd3e3a], c_25_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close25 : Refutes (483585, 1421216, []) :=
  check_sound (c := cert25) (by decide +kernel)
private def c_26_0 : List Nat := [
  0x7d3500c1b5b48aa789a5a3af8cd03ccf790d0d00bebdc1bab9b6b1b0a989abaa36357c0d00bab9c1bebdb6b1b0a985abaa0b0d580b008695858f8da988ca4b4b,
  0xa1948d8ba8869998b49e88a08f879b8eae859190b59fa789a5a3af8cbebdc1bab9b6b1b0a98aabaa635fca474bcb1c302dcc4a60cd0b21ce534f0d5529793f3d,
  0x6e2e02214a26276d3f00bbbec0aaac88a9b0b2b7abb1b6a1ba8b3f812e7576322e00c0bbbeb7b28bacb6b1b0a988abaabaa1422f82752e3f00c2c3360095a29a,
  0x260085918f8aa788a2a0a98cb493516e0676009596979b90ae89918f8aa788a2a08cb592b49e8694858e8dafbab9c1bebdb6b1b0a987abaa36c24c0e134fc551,
  0xa5a3af8cc1b5b43536c2635f3f1e29c5793c1e00c1979d98ae8bb49c8694858e8daf87b5922e4076135b1e264a020b1e00bab9c1bebdb6b1b0a987abaa26276d,
  0xb0a985abaab892df7f8381095a58030300bea1bf8a88a0aeb1abc0a68ca8b28b879daca9bb9edfe0e1322f747f6b3b806c24240095a288989986a88b9f8aa789,
  0x7903060b4a1f2609685b0e0300bebdc1bab9b6b1b0a98babaa4341810900aebea685918f8aa788a2a0ab8cbd935324033a526f0903008ca88bbd93bcb3adb6b1,
  0x37793468064a240300b4b5c125262400b592020b060095a299a88f91a088a19f8aa7a5a38c93858e8dafb59c89a49b879d869894ae8bb4961e5335c2635f2d29,
  0xb4b530313375060088a085918fae8a35361e5303c576030095a29899a88f91a088a68aa7a5a38cc1b5b489a49d9bae8b8694858e8daf871e5335c2635f032e40,
  0x1d396b82420200b18a88a0aba9c5732500c0bbbeb7b28aacb6b1b0a98babaabaa63e3a7e81391e0088a2869995af8c5f03060300aaab88a9b0b1b6bdbec1b9ba,
  0x8fa788a2a0a8a5a48c86948daeb49e9b85908eaf89b592b68abd9abaa6b1879dabb7b2b0a98bacaac0bebb0671034bc217140f36516e767b49242150021e257d,
  0x98b086858daaa9b99214ca47cb1f1bcccdce185b492c0b60d050cfc4c6c7c81a644e041d00ba96c9111a00bab9c1bebdb6b1b0a986abaa181a661800c1979691,
  0xae949d879a8d8e851dc536c4ca4718cb1b5bcc2ccd60cecfd1d2d31e167d7e3e1d00b086858daaa9ca4ed41e0097b59c9a9d94aeb4a1a8998c879b908eaf898b,
  0x1e1f50115677070700b6b1abb7b2b0a98aacaac0bebb7d7e3e1e008aa788a2a0af8c030671021d0200bbbec0aaac8aa9b0b2b7abb1b697ba8c989986a88ba1b4,
  0xb597071436c50700948e8795858f8dae88b6b1abb7b2b0a986acaac0bebbca47184c0b07666719070097b59c879b8eafba968591908aa789a5a3aa8cb99316,
  0x958696b4c10302074bc2170f4c797614020088a2a0a7a5af8cb59f89a38591908ab6b1abb7b2b0a986acaac0bebb020307717929c2c4d555c6c7c81a66671907,
  0x95ae8aa788a2a0af8c02074b185e061d710700c1b4b596869998ae8ba889a5a4af8c02c2170f627b030700b4b5c10940030097b58cafa3a589a78a88ae8d8f85,
  0x9c20e020095a0a288aea4948e8d87a18ba8869998859190a9b59f8aa789a5a3af8cc1bab9020763037a5f0670ca474bcb2dcc60cdce0d5529793d1e09008699,
  0xa0078aa789a5a3ae8cb49f707828090002070700aaab8ca9b0b1b6bdbec1b9bab4b544454684070098af88a28699958ba889a5a4ae8cb49602075f6306035e7a,
  0x245c690f0d00c1b497a29507a8998c88a0918f8a858e8dae86989489a4879d9baf8bb59636c2c5093c135e620603540a49245c690f0b00b4b5c10b0a0a0088a2,
  0x3815616a231100c1b5b49607a8a5a48c9b85908eae89879d869894af8bc20d170e7a4f03245c0d0007a8998c858e8dae86989489a4879d9baf8bb596c2624903,
  0xa0bc2170e4a4d787a13516ed60122d7d8d9dadbdcdd111e19570e00b088a0a9ba9f89a3859190aa8a722b56de1900a6b997a88699988cb08b879daaa9ba029e,
  0x87b992c20b0d0a0e5e620603544d0f1469516e1e012216206a48040100c196948e8786958d078ba8a5a4ae978fa788a2a0a98cb492b5029e89a3859190af8a0d,
  0x1b490a544d1d0e00014b0d000187a98d8e85948604470b0001ca040007a89998ae959689a49baf918f8aa788a2a08cb4b5029e97ba9cb08b9da98694858e8daa,
  0xb2b004a985acaac0bebb58590c0c00958f880f8694858e8daf87b50b0d9a4d4a1c11000e01180f0007a2998cb40b9a948eae87a0918a8695858f8daf880d5e06,
  0xae890f879d869894af8b7a4f03245c0300110a0a001305050093a8b0018c99aaa9ba1192b5020b9e0f879d869894af8b08616505225c0500110c1300b6b1abb7,
  0xc8067cc912660100a3a58993aea0a78a07af8d8f850f02ba0e96b99f88a2869995aa8c70064d0c0878102a5d06000596030eb910030007a8a5a48c0a9b85908e,
  0x3018caaa3a589a78a0277010011931302ba0802000597010eb915010007a7a5ae8c04a38591908a0d89bd0e96b6b1b001a986abaa7809c455c6c7
]
private def cert26 : Certificate := ⟨8, 8, 255, 63, 73, 73, [0x855842a8214a10500827841382096104a, 0x9f104f7827ba121d090d0485c241a10ae, 0xb4585a0428b6145a0a2b0515427cc13e3, 0xc120607c303c17270b8f85c782d22168e, 0xd6b0696834a81a4a0c74863a031c618e2, 0xebd06f04377a1bb80ddb86b7035b61ad7, 0x104a082404064202c1011076283b0e1d84, 0x120c8898844be225c11290827041322095, 0x17ca0be4c4b2a258f12c2890a4484c2423, 0x18338c19860602fab17d50be945f322f98, 0x1a4b0c6606326319218880c43c6218310a, 0x1b820d6846b40359c1a7d0d3e469383497, 0x1cf18e42c721437ac1ba88dc286e123705, 0x1ecc8f6587b283cd31d8e0ec6c763439e4, 0x2020900f4800840031ef88f7887bc23d9a, 0x22a31151489b844db2155902ac81544042, 0x69bc34ddda6ecd375240711aa08d4646a2, 0x69c034dfda6fcd37d69be34deda6f4d379, 0x69c434e1da70cd38569c234e0da704d381, 0x69c834e3da71cd38d69c634e2da714d389, 0x69cc34e5da72cd39569ca34e4da724d391, 0x6a0634fd9a7ead3f469f9b4fc9a7e2d3f0, 0x6a0a3504da824d4116a083503da81cd40d, 0x6a0eb5071a834d4196a0c3505da82cd415, 0x9ef5cf7a67bcb3de49ef1cf78a7bc2d420, 0x9f094f8427c1b3e0a9f044f8167c073ded, 0x9f27cf92e7c913e479f0dcf8667c2f3e14, 0x9f46cfa2e7cbf3e5d9f2dcf9627ca93e52, 0x13e8e], c_26_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close26 : Refutes (483585, 1547936, []) :=
  check_sound (c := cert26) (by decide +kernel)
private def c_27_0 : List Nat := [
  0xa8aaae616100a3a47fa2a8a9ad606000bd0ccc008fb00c0c0081a286887e8e7f46460083a2898a7e9c8250500085a79d9e82a18476760085a791927fa1845d5d,
  0xacb534340080a286877e8d7f43430085a7999b81a0836c6c0098ac2727005d760acd008fac0a0a00b6ca50b846babbbccc606113cc00b1b2b4131300a3a57fa2,
  0x7e7fa848480085a69c9e82a08371710083a6898a7e9c82525200abacb53a3a00797a3c3c00b1b2b43c3c00a3a583a2a8aaae7a7a00a3a483a2a8a9ad797900ab,
  0x90b0101000ccbe4346bfc0c1c2c3c4343c3ac55271c6c7c8790c5170050c008caf05050085a39c9e82a08370700083a3898a7e9c82515100be48c97900a2a386,
  0x91927fa1845a5a0080a786877e8d7f4545009aac2c2c0093ac16160085a78e927f9b81595900be460ccc6c2752005d76cccdbe46276c0c51000c106061130c00,
  0xb0b53e3e005d5e3f3f00b1b2b43f3f00a3a584a2a8aaae7c5e00a3a484a2a8a9ad7b5d00afb0b5353500be485d0248008bb0020200a2a3917f84a85e5d0085a2,
  0x4b0085a79c9e82a083724800be464351525916272c4550b85ababbbc48bd353f3e5d5e1e1e0097ab1e1e0084a69496809d82645e0085a69d9e82a184755d00af,
  0xa3a57ea2a8aaae555500a3a47ea2a8a9ad54540095ac1b1b00162c4b3f39022e4d520083a3888a7e99814d4d009ab02e2e009fb039390082a787897e94804b,
  0xa3a581a2a8aaae6e5200a3a481a2a8a9ad6d3d00abacb53d1e0051be43461e485259643f383c1060611313009fac383800393c1b4b025455086400b1b2b40808,
  0x7e99814c2900511e13b66c482c345d5e32293d6020200097af20200084a39496809d8262600085a39d9e82a184733d0098b02929003d52323200b1b2b4323200,
  0xb0b5313100624e0303008cab03030083a6888a7e99814e4e0085a6999b81a0836b62008bac010100afb0b53b3b0085a2999b81a083695e0029b94c0083a2888a,
  0x1351596c03393c030090ac0f030013b6b7512038b93c4c5e3b010331590a104b331d010095b01d1d0084a38d917f96805633003133523100b3b4b5333300af,
  0xb3b4b5421300afb0b5410500abacb54003005113b6b7013f032e32b9270f48393a4d10624e05010085a3999b81a0836a1000abacb5300f005101032e2c3201,
  0x83000545508080083a7898a7e9c82532000393a3c1d0003055db60913008fab09090085a691927fa1845c0500010303000305131d0300a3a585a2a8aaae7d1d,
  0x8e927f9b81581d000d3f1e2c13be460d00033e2e5d05320f621d30ca33160220450d0d008fb50d0d000208020082a287897e9480493300033e055d340920be02,
  0x27008cac040400030d200f621d2943162c2e27cc200084a79496809d82652e0084a78d917f9680572c00b60eb7b9290003314629621d0e200090ab0e0e0085a6,
  0xcacb04271f0f32183031240d00b1b2b4242400a3a580a2a8aaae683100a3a480a2a8a9ad67300093b01818000320becab70fb9621d0e0f0097ac1f1f004b2c0a,
  0xcb0404009fab371800010d4c5e040e3b3c0f0083a7888a7e99814f0e000d0301b6b70f0911710e4c5e04090081a786887e8e7f471100abacb5110f00010d20be,
  0x310f0093b319190095af1c1c001724271700a2a3968084a86627009aaf2d240093af17170095ab1a1a0080a686877e8d7f4420008cb0060600afb0b507070001,
  0x741c0084a59496809d82631a0098b32a19009ab32f17000124103d6017100097b021170098af281000030d01091db6b7130f3a180e04080706201a1710521c19,
  0x9aab2b170085a29c9e82a0836f0f0009be46090003b6130f7134092e1009001e3e3f100003010f71091d13105217191a1c20090097b422200085a59d9e82a184,
  0x10be430f1f2e2c0ccc340e080717151d1214610f00b3b4b5141400afb0b512120093ab15150082a687897e94804a17000903be43bfc0c1c2c35a0f1718620f00,
  0xd0fb6b7b912140a713a0e0408070400090a0fb61417151018310a00b3b4b5251800afb0b52310000fb6102e2c0a0a0098ab2614000309621d291200010d0903,
  0x3000d350e110e00a3a582a2a8aaae781100b3b4b5360e0004035d0d000d0f09070e11120c4b0c001b160e1200ca501000070a430f0007be0a00041307000903,
  0xf100c08060e04022e1f030300030d070b11050300a2a3927f85a85f1100a2a39e8285a8770b00030d043d0504008faf0b050085a391927fa1845b0400040305,
  0x100030a08050007030a02020005034b030005032e0700030d340300050f011f05000305c3050005090fc2050005090fc10500050a07c00500070abf05000a01,
  0x20104010005030106
]
private def cert27 : Certificate := ⟨8, 8, 255, 63, 205, 24, [0x90d0485c215610aa08530429420a0104b, 0xa2d8515828aa13ed09f184f8827bc13dd, 0xb9205c8c2e3e171e0b4a05a382d161681, 0xc738638c31c418240c118607c303c172a, 0xd6d86b5c35ac1a5d0d2b8695031de18e8, 0xebd06f0c377a1bbc0ddc06edc35c41adc, 0x10480823c406a202c1011076343b0e1d84, 0x12c28909848462419112f8897044a42095, 0x18180beac5f4a2f9917cc0be4c4b30258f, 0x18c90c440621e310b18850c19c60cc3061, 0x1ad00d3e869ea34971a4b0c660632e3193, 0x1c850deb06ea2370a1b848dc146e0835a1, 0x1e6a0f34c763439e41cf18e78473be390b, 0x201e900f0800840031ecd0f6647b2a3d94, 0x215610534815640aa20541029880844041, 0x69bbb4dd9a6ea480f235191a8889b844db, 0x69bfb4df9a6fad37c69bdb4de9a6f2d378, 0x69c3b4e19a70ad38469c1b4e09a702d380, 0x69c7b4e39a71ad38c69c5b4e29a712d388, 0x69cbb4e59a72ad39469c9b4e49a722d390, 0x6a0634fd9a7ead3f369f934fc5a7e0d398, 0x6a0b35055a826d4126a08b5041a81cd40d, 0x9ec4cf6227b0ed4206a0eb5071a834d417, 0x9ed74f6ae7b533d939ec8cf63e7b173d8a, 0x9edfcf6f27b733db89edb4f6d67b673db0, 0x4f8c67bdb3dc1], c_27_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close27 : Refutes (746529, 1552288, []) :=
  check_sound (c := cert27) (by decide +kernel)
private def c_28_0 : List Nat := [
  0x76a23331323415aa008f6fa904a9008d636a889694999897958e8c8561898737090a40a9007a9396769068647e87861c1b16175151006270616a698563a231a8,
  0x8f789373aa1346a23331153a18140f2b00908c87918d8b8566888698969458592b14009694999897958e8c85628987131447130085706a636271616b698a648f,
  0x638e959498967a908c8b856887867c6d666271616b698a648f7393781e4d1f1b1c5e51a92b3a340e19141b00636a706971868862858b8d9176647c616d6b8a66,
  0x989694908c8b856487868f7d161e4d171f522e2317008d6379889997989694958e8c856789874a2e2d5d2e0062757467846581808a688f7244570b1c00929989,
  0x6389879896946683647e7c8a688f829378a89a1e4d1f1b1c162e4e2919141700938f76908c87918d8b856488869896941617155253271600929993958e638976,
  0x85678886989694a233353f1344aa4202235b5c2d0a009694999897958e8c85618987090a400900949698868863858b8d91878c90174b4c1f17009992958e8c85,
  0x856888868f7a63796274708a67093f084031350a13055f191a411b0093966e90686784878602035a19006b69618474647e6275718a68936e8f7d908c87918d8b,
  0x827e7c668365817f8a688f7b8d888e64616b89859998973f020840035b294e55213b3c281f00647c616d6b8566399d1e00929987898c8e956a6169936f918d8b,
  0x868f7a8d888e63616a8985999897093f084441055f1a373820280086888b8d919299878961858c8e95936f093f08401f1905230091939295966e908c8b678786,
  0x1f06009272936f658079778a67918b68868f7a8d888e63616a8985999897093f081b9a9b1e23281c0b05495f1a3738201b00928475796274708a67936f918b68,
  0xe550e0093967d9064616b878624253d2000908c87918d8b856788869896945b5c2d1b00918d8b8886999392958e8c85618987966f093f08401b060a9a9b1c1e,
  0x8d9182937398688a7c7e64837175627484676e969487898c8e9592998f6f06a2a3a7041c011b2c025d2d034320424e0e112a590600728f73668365817f8a680b,
  0x9b1ea4a52300989694908c8b85688786a22b09060a11052f5e1d0093986f918d8b8561888605073f05006f8f987a8d63616a888504091a1d371100868866858b,
  0x1723181d9a1c4e161600788f766683817f8a687b937d6580637977866716181555252224481600908c87918d8b8564888698969452532725001d17a62323009a,
  0x6274708a678f729a5e04093f0840191149410b11007a8f769392958c878e8996949998978d68647e888517161a152526545027304f1500788f6683647e7c8a68,
  0x33aa2b9e13369f460ca0a11600788f7a647c616d6b8a66989694171d2318161aa7153a062f1105150068906f918d8b8886999392958e8c856189876580776379,
  0x8987172f30601700716b6964156377616c6a8a658f728d6862758885061634360b451317007f6d66716b69646377616c6a8a65918d8b8562888693729aa33e9c,
  0x4041190d007c6d716b6964156377616c6a8a918d8b88999293958e8c8562897296739066657f87863a343613460f120c470d10560c009694999897958e8c8568,
  0x616c6a8a658f72170d9a0434360b0d009496988f6f2f04051104009496986f918b868d6988999392958e8c856189871563796274708a672fa20c07053f350813,
  0x8c856889870b062f3004600400776c65156270616a698a638f729a36320b0b00728f658a6a6c6177631564696b71620d061634360c0b0d0062716b6964156377,
  0x8a658f7b0d04a2330516362104006f98969469918d8b88869993921563796274708a67958e8c8561898704a20607052f353f130841401905009694999897958e,
  0x1f07000504061c0a00050b080005069b0700059a0600a20505007b8f658a6a6c61776315046485696b7162330a0916360c21050062716b698564156377616c6a,
  0x30102070a200100076e080a93020200016e080a960303000987896785018c8e955d0100070a9293992c0900010a1b0700076e0a088f0101000704080a061e09,
  0x30102140100010405060e010001688a7175627e64044201000282070a932a030001688a7c7e648366044e0200
]
private def cert28 : Certificate := ⟨8, 8, 255, 63, 71, 56, [0x90b042c8215e10ab08530415020a0104b, 0xa2f8516c28ac13e709f184f78243e121a, 0xc0f85ca02e48171f0b4985a382d141462, 0xd2e0695c34a618ef0c76063a031c61824, 0xec60761c3b061bc10dde86ee035b81ad7, 0x12cb896484856242612110897c412a2090, 0x186f0c37460ce303217d58be945f322f93, 0x1a4e0d25c6324317a18bb8c5d86220310a, 0x1cef8e440721637ae1b850dc1c6b4234fa, 0x1f540fa9c7b343cd91e6a0f34c763839e4, 0x226d902ac811e404220049001080063eab, 0x240a1203c901c46a8235191a888a9444dc, 0x69be34deda6f4d37969bc34ddda6ecd375, 0x69c234e0da704d38169c034dfda6fcd37d, 0x69c634e2da714d38969c434e1da70cd385, 0x69ca34e4da724d39169c834e3da71cd38d, 0x69f9b4fc9a7e2d3f069cc34e5da72cd395, 0x6a0935045a81ed40e6a06b5031a7ecd3f4, 0x6a0eb506da834d4186a0bb5059a828d413, 0x9ef5cf7a67bcb3de49ef1cf78a7bc2d41f, 0x4fa2e7c9b3e4b9f244f91e7c073ded], c_28_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close28 : Refutes (483585, 1029792, []) :=
  check_sound (c := cert28) (by decide +kernel)
private def c_29_0 : List Nat := [
  0x92938e8f0f10126a0f0098959a9794839c879b84331c2f306c71161e008e8f9d1c1e1c0093929d9a99908d8c1e226f1e008c8d90999a9d92938e8f3334387433,
  0x417712008c8d90999a9d92938e8f393a3e7610007c7981857e4861090d007a967f97780f074e670309008c8d90999a9d92938e8f07090d5a07008c8d90999a9d,
  0x55461a220083797b877a9984434b1434007f807e858188967c9a979483797b877a998407441c61104c33662330580b434b1422008c8d90999a9d92938e8f3f40,
  0x9d9a99908d8c2e32720d007a83798b7c7d8a7b33441c1e0d10561252220909007b87967a7f83817e97949a887d8b7c857999860744224c1c4e5e610b10345625,
  0x7e99882e055f5c2432007c857a837999884643242e00879b849c8333711c166c2c0087837a8a7b85797d8b7c451c4d3351471210571e008e8f9d2c0d0d009392,
  0x877f7c8579967e977833090d311e660f2c47384962030900323838009a979895949b889c85100d38201f266e38009a979895949c83201f6c38009a7881857f83,
  0x7a877b887d8b7c9a979496799b99989c83094c0d1e512a311024550b39383249211c6c240080877f81857e66612c390079967b97841c334953132c009b999880,
  0x8d90899298999b7e837f9c79857c7b8a7d7a87094c510d312a1e24471c1d6c5e0121286f771709007a797f837e9378425b0101009b92919c831c1d6c1d008a89,
  0x967e97780f496203030085797d8b7c7f7e98999c839b9192868e89908d8c0d1e0947561c5e17211a6c2d017218277701007f7e7a83799a785c43051700868e8c,
  0x6639330b5143180100807f837e849a97947d8a7b877a99890d07665e152c0b504b2a18009b9998010d1e091738031c21180300839c859b88100d6c6e26180079,
  0x85798a7b7d8b7c4b6433030d441c05485210125605000522050080877f9a78346405050080877f9a781e6605030080877f9a97947d8a7b7a8379090d1e011003,
  0x4c330534140a0b5c4e10032358010099847c7981857e1c144861170b009a97947b877a9b99980b1e0d4c33370a0a009a979895949c7b0b0a540a007f80877a83,
  0x989a887c7981857e99781c484505210925465f040a007a797f837e9978435c040900799c7e9b784a6306050001070300797b8799847f837e7a9788967c090144,
  0x9b99981c48450a6533520b6717164a02080c9e0200799c7e95784a630202007b9c8092919b999895785469080c029e1700899788968b10122923750b00837a9b,
  0x8b979481857e849c7980877f9b99989a897d8a7b071c45480d10020f653352120b67110e753c5f21144a640c2b500200837a857c80877d8a7b967f849c799291,
  0x780f4f68060a007f81857e7b877a83797d8b7c9b999802075d600d10084d45570c0a2e0800849a867d8a7b151b500a007a9c7c9b880d4f592608007a837c8296,
  0x6680e0098959a97949c7a2f304f0e008396879784330b026b70130b00010b0d0083799b989a84807f7b877a997808070d4d450a310915644b040b007a9c7f9b,
  0x1119b800f9c7b035469060600110f0f00010811009a8499787b877a080b0e091115044b0b0080877f9a8408096415110098959a97949b789c7f080f070e2f30,
  0x857e9a979895949c7c070c045f3c3b5904007801119979857c7e815f46040f0001110f03949598979a201f050500807f7b877a997808644b0408000102020078,
  0x94979a959835360607008b79857c7a879a89960d02837d8a7b9786030111480b4d5712080e2b6b5005190f0404009c7c968b9b99980c0459753d04009b997881,
  0x11090f0e256b0606007b7a83799a978496879895944d450a33201309702f060085797d8b7c01037b7a9b99980d87968a978948570b124d060407377073290400,
  0x402010b0100027a877b034d02000279837a0345040006880402972302000583020d966b020005850206966d060004100600060505009a04889602830d0301
]
private def cert29 : Certificate := ⟨8, 8, 255, 63, 87, 51, [0x135589a8c4bb225d812eb897544ba625d1, 0x13c489dfc4ed426b6135a09ac04d5c26ad, 0x14050a0144fc427e113f009f784f24278c, 0x14188a0bc505c282c14120a0485022280f, 0x14410a1f450ec2875143a0a1c8506e2835, 0x14548a29c514c28a4144e0a22851122887, 0x14818a40451fa28fb147d0a3c0515e28ad, 0x14aa8a52c52762939149a8a4cc52642928, 0x67f3b3f999fc8cfd667eab3f4d9fa2295e, 0x681e340bda052d00c6805b4025a004cffc, 0x6834b416da0b4d0586829b4135a07ed03e, 0x686134301a164d0b16857b42b5a10ed06f, 0x6885b4415a1d0d0e76872b4379a1b0d0c3, 0x692334821a3e0d1ea68d8346a9a2c6d12f, 0x69fbb4cbda618d303696a34b2da500d24c, 0x69ffb4ff9a7fad3fc69fdb4fe9a7f2d3f8, 0x6a03b5019a80ad4046a01b5009a802d400, 0x6a09b5045a820d40e6a063502da814d408, 0x6a0db5069a832d4186a0bb5059a82ad414, 0x26f62d4206a0fb5079a83ad41c], c_29_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close29 : Refutes (483585, 1568672, []) :=
  check_sound (c := cert29) (by decide +kernel)
private def c_30_0 : List Nat := [
  0xa07c290e0f0e00a1a3a590926c8f96989d91979c7c9b0f0d4f50130f00a2996f939c97968f6c9190a37ca9634f0f0f00a09ea7a5a49d98968f6b92900a0c490a,
  0x3664f009b7c0e132a0d37009c97919d98968f6f9290a5a3a161622a2a00996c6b73938fa7a09e0f371213009c97919d98968f6c9290a5a3a14f50130f009ea7,
  0x7086a4f4b0c1b1e00a09ea297919993a3a1a7a5a4986d6b74928f501d563b1e0c3a0c009c97919d98968f6d9290a5a3a154551e5000a3a0789c72718e919004,
  0x97919d98968f6e9290a5a3a15a5b27270080a0876f8a6d838190711624513a009399a2a1a5926b989da0a3799c97968f7291906d836c7e7a95719b840a4a0b49,
  0x789b87996e6b75938fa7a09e4c4e3a340a4a0b490331232741263a009c97919d98968f719290a5a3a16768313100859b806d816b76748f6f3a271f15383a009c,
  0x5e15183d29006e886c7f7b9572a7a09e996f6b76938f0a371e3a4c2920461e009ba0851f27202000887b718e7f7e726c7a7473956da29791a5a3a19d98969290,
  0x22009399a2a1a5926b989da0a3799c97968f7291906f8a6d838195710a4a0b4907086a4f2952290084886c7f7b8d6f8b899572809b826e866b77758f700c1b4c,
  0x97a2a1a3a09e99866f8977769370a7a5a4986e6b75928f9b820a4a0b2e473e442840220c182200856f8a6d838195a378a79b87a299978f719391225204252369,
  0x8972a3a0796f8a6d838195719b840a4a0b49235e08074f521b0c25009b7da7a09e99706b77938f13102e472300708d6f8b896e886c7f7b9572295e4c22220091,
  0x90a5a3a165642f23009399a2a1a5926b989d708d6f8b8995a0a3799c97968f7291900a4a0b492225235e07086a2200a299979391a5a19d98968f6b9290708d8b,
  0x728f96979c79a3a0926b989da1a59399a20a4a0b491e222507086a4f520c1b0700708d89718e6f8b8a9572a0789b8c5e602303312b25009d98929c97968f7091,
  0xc00a3a08c9c706b7791902d2c480b00a09ea7a5a49b789d98968f719290303201680a006c7f7e718e6f8b8a95729b7c4e600d0800849b719581836d8a6f9091,
  0xac05080a01b6316903040b5e581b1f010087a79ea2996e939b78a0a3809c97968f6d9190ac272426315c010c1617541b0081766f6c7a6b7473956d9b7c39340d,
  0xa79ea0a299978f6d9391a382501d19561a030300a0a3809c706e86919016175903000701010079a299978f719391a0a3786f8b89708d6e888695729b85b4b5ad,
  0x1896b777695709ba7a09ea299978f6e9385a3809c6f6d819190a90345201f2716265c21175303009b82a9aa031804b0aeaf03006e866b77758f703dab0400,
  0x7007c9b856c7b6b75738f6e0e2a0d1f35050003ac040001a9030c03006c7b73016b7775959b7d708d6e88868f72a082a9aa03363f100423ab57b119b250b303,
  0x36344e183850201c5f08009b8c312b0800897781766f7a749b7da79ea299978f6d936c7b6b757395a382a0809c706e869190453923183350101d5636171a1659,
  0x7b738f829b85a69f9e6d74a86e6b7595949a800723080e102a43333513181f093c421408007b756e7a736c7f7e959b826d816b76748fa084718e6f8b8a907208,
  0x816b7674956f343902050072937e7f6c8e71799e7890898b6f8d7076776b0104a0a77d9575866e0305130f0e3f111208435d02064d02007d6f89777690707a6c,
  0x201040702000602020006030f0300056e9573756b7b6c01360600058006089b150500036e8f73756b7b6c04350800036d8f73746b7a6c043306006c7a73016d,
  0x3027d0106a011010005709575776b866e013f0100
]
private def cert30 : Certificate := ⟨8, 8, 255, 63, 61, 50, [0x857842ac215210a6082a04140209c104b, 0xa2b04f9c27c613de090f84868242c1215, 0xc0f85ca02e48171f0b8f05a382d14145b, 0xd6e06b5c34ae1a530c740638c30501824, 0xec60761c3b061bc60dde86ee035ca1ae0, 0x12110897c44b62099104a88240405e202b, 0x18308c0cc5f562fa517cc8be4c48562426, 0x18bb0c440621c310a18778c37861ba3067, 0x193d0c9dc63fe319818cb0c64c63103177, 0x1c858e4286e1437081ad08d3e869383497, 0x1ecd0f65079b23cd41e698e8fc73c839df, 0x2055902988084403d20049001080063de7, 0x235191a888a9444dc226d90ac4855842ab, 0x69bd34de5a6f0d37769bb34dd4901c46a8, 0x69c134e05a700d37f69bf34df5a6f8d37b, 0x69c534e25a710d38769c334e15a708d383, 0x69c934e45a720d38f69c734e35a718d38b, 0x69f8b4fc1a730d39769cb34e55a728d393, 0x6a0735035a818d3f669fab4fd1a7e6d3f2, 0x6a0b35055a828d4136a0935045a820d40f, 0x6a103507da83cd41d6a0db5069a830d417, 0x9f0ecf86e7c313e179ee9cf6d27b653db1, 0x27cbd3e5c9f2dcf8fe7c7b3e3a], c_30_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close30 : Refutes (483585, 1040032, []) :=
  check_sound (c := cert30) (by decide +kernel)
private def c_31_0 : List Nat := [
  0x9100909a9000908382999000908283989000908180979000908081969000907e7d959000907d7e949000907a7993900090797a92900090757491900074759090,
  0x90392d007b7e817072777176787a83912b57582d2b007c717f7372817e7b595a2d91007b7d8072737f717c787982912a595a2c2a007671777270807d7b57582c,
  0x319231007b7e81707277717669751292494a1792007569837a787c717f7372817e7b12154b4c179200756e7f727c7371817e7b2151502691002a2b2d39008460,
  0x1416006974111414007b7d8070727771767879829414494a1614007c717f7372807d7b4b4c169400746e7f727c7371807d7b312d392051502593005e675c3991,
  0x9500957271ac9500957172ab95007073aa9500787a83319406060093a79400937370a693007073a593007671777270817e7b3a3b0831005e675c9039312d9330,
  0x6367612f3c0303005d6a5e33439333009493930093a893005e5d636a623343034300a90303005b780395030095b09500957574af9500957475ae9500957370ad,
  0x66696a5d5e675c756e33069003433c362d0f321012352e210f00675c5e6a5d796630340f4300746e7772767170807d7b204f4e253c005c675e2f039303005e5c,
  0x2e7170a12e007072a02e00109f10001073729e10001072739d10001071709c100070719b10006367612a1433033c0f433e0103005b7401850100606c79847a,
  0x70807d7b3a3b0707005e5d636a627671777270807d7b3445013a3b073400817e7b845e102e0508383500827978940505002ea42e002e7371a32e002e7273a22e,
  0x7671777270817e7b494a172300755b85020200787a837982232407070066745e845c67353407303831868f0c07008463755b35900701854802070076717772,
  0x1403071606028515094203006575666761636a62746e7f727c7371817e7b152a141606858f090d3e462051502615007b7e8172737f717c787a8323154b4c1715,
  0x7566846274036d796b068f86023e4042920d4718171e1a3320007671777270807d817e7b846f5354282952170063676116060291923f15002a03030061846574,
  0x8310285470110363d090b595a2c0e00606c5d826e74657c717f7372807d7b8501362209595a2c1000845d90370800817e7b845d102e05083705006367646861,
  0x6c5d636a627482657c717f7372807d7b8505473401103644090b595a2c050079837a5e5c78668462606c5d6367617482657c717f7372807d7b331c1d05342f0e,
  0x7b858f868788898a05029008360d32118b8c8d091357582c05005e675c2f8e090066646861757a6b7671777270817e7b8f860e33050d41191b53542905008460,
  0x7b171a5227555629090066746569638461756e77727671705e675c807d7b8f86050c850a123f4221014f4e30250800606c5d7566845c7479697671777270807d,
  0x1000797a6d84036f1e1f520e0063676468617a6d755f0306023f411f04170b00755f746b84036f068f3308090418520a00796b84036f837a787c717f7372817e,
  0x676468617a6d756b0716068f860c02143601470d3f41911f19171100606c5d5e675c66636a62755f746b84036f1516068f8602200136300a0b0d460e17041852,
  0xa10871200072b1100080a0202000a8610000a8f0f0008060a00073908001007080700030f05080a2d080074661606868f100c1105100074606c5d84626663,
  0xd460e0101000a6167635c5e303e010100755f746b84036f068f09041852040007110317070012078b0700120f138a1200120a10891200120f138812000a8513,
  0x20166100f750d01000111080b0100010a050100016c1103844d02007408750f106602636a6211070c04330b
]
private def cert31 : Certificate := ⟨8, 8, 255, 63, 115, 47, [0x135809abc4d5826ab13380973c4b9825cb, 0x13db09ed44f6827b113d809db84ec22760, 0x14340a0c45060282d14160a028500c2805, 0x14688a308518228a514520a1b850da2869, 0x149a0a4c451fa28fc147c8a3e051be28d2, 0x67ef33f699fb2295814ab8a55052a62935, 0x682a340c1a034d00c6805b401da006cfdf, 0x6861342eda174d0b9685b3421da10cd085, 0x689834431a1d0d0e768733438da1bed0c3, 0x696cb4b51a5a6d27e690834835a410d207, 0x6997b4cb9a628d311698634c2da614d2dc, 0x69fe34feda7f4d3f969fc34fdda66ed334, 0x6a023500da804d4016a0034ffda7fcd3fd, 0x6a063502da814d4096a043501da80cd405, 0x6a0a3504da824d4116a083503da81cd40d, 0x6a0e3506da834d4196a0c3505da82cd415, 0x9f544fa967d493e826a103507da83cd41d, 0x9f74cfb1a7d6d3eb59f594fac27d5d3eab, 0x9f80cfbfa7df73ef89f7acfbca7ddf3eec, 0x9fec4fd6a7eb33f569fa9cfd427e0d3f04, 0xa032d019280c740609ff14ff867fbd3fdb, 0xa06b5035281a340cfa06650326818d4067], c_31_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close31 : Refutes (746529, 1047712, []) :=
  check_sound (c := cert31) (by decide +kernel)
private def c_32_0 : List Nat := [
  0x9a98677b6e69836571708e6a937ca5363e4441260d08373f170d008d92666d916965708c899b76a5419e3534400d0d0097969d9c9b95918f89698c8a26285b26,
  0x65716f8e6aa50d079e32363e14173a280089677b6e69836571708e6a937ca50d07363e373f17090097969d9c9b95918f89658c8a070943070099908b928d899c,
  0x67937637310a0d0099928d9c989591698c74656e6d8e67979a7694908f89668b8a9ea50d0709265c275b28310b0c48090083696e707b67896d75667a937c6880,
  0x8d9092998e6f716580687f09936d75676e74707b37310da1321d3a114a0c1012490b590f0b009c9b9d979695918f89668c8a13114911007b70696674656e6d8e,
  0x746e677a807175656f6d8e68937c669a7799928d94908f896a8b8a9d97960ba13032143a3317114a105f5d2b0c0077978a8b83696a94768c66898f9195989a9c,
  0x7765716f876882806c099c989a95916a8c94908f89678b8a977c0c9f0b0a3f0ea03952a6a7a80d2c195e4f180f0099928d94908f896a8b8a9d97965f5d2b0d00,
  0x151b18511619540c0094908b95918f89678c8a9c9a984f501c10008e6d75667a937c65716f6a87688280896c090f330c0b1417a83952a7a60c00766983708e93,
  0x7183697f098e6d6f6575669394908b95918f89688c8a9c9a980f330c3f1d55562412008e6d6f6575669d969799929089678d7a9a7c946a68808b8a0f330b0c10,
  0xb9268656f8d89073c0f00a1a2a30c0066756f6d836571708e6a93099d969799929089688d7f9a7a9469677b8b8a0b0f330c3f1d121e2315571f164c0b006a70,
  0x6a876882808e9c98937e9a9591658c94908f896c8b8a970b7312a40c3907174453081a064364050c008a8c68898f91959b9c9d96977a9314a40c0f2325561200,
  0x808e6c937c916a65718c899c9a98120744081353170d422c13008d9299989c8c659195937e9a970b7394908f896c8b8a074408431a0605641300716f7c99928d,
  0x99730b6679756a876882808e6c93779a7ca904a10c101b5146530e190d12007c936c8e808268876a730b09120c13a1a99f04a053170c009992908d8b0b876882,
  0x6985848e6c918c926b677d8d899d9c9b0c101b511ca1a99f04121516551da05a134d4e2f12006a87836b886985848e6c9386585a29130096979d8b8d67899092,
  0x8b8d9092990b989a9168656f8c899d9c9b0744080f3b250f000c100c00898d6e6567920b96979d101b12073810009699980b73979a7a94908f688b8a93097f88,
  0x739a970b72946c6b888b8a074408430f1da0104b06050302600f008d9299989c8c659195886985848e6c9a970b7294908f896b8b8a074408435a130302611000,
  0x9c8c65898f91950c677d787468826679758e729a970b73946c6b888b8a074408434546030206056012008d909299989c8c65898f919593097f0c6984677d7b8e,
  0x688065716f896a9f0f120a05a03905008d909299989c8c65898f91950c6984677d7b8e729a970b73946c6b888b8a074408434b10030206056005008d90929998,
  0x9304040005a906000b070505008a8b6b898f9094720b979a81938e7478667d670c8d6d6592686f758c9195989c99440843053235114512200302610500930976,
  0x8b8a01082e03226202213d0100720b059399928d94908f896b8b8a9d97960163612d0800667978046b886985848e6c93060976475a0a070005a1060006730b05,
  0x708030002010d010002770601930e0100016c8e757966826804460100016c8e808268876a045302000701010093059c989a95918f896b8c0b7297819468656f,
  0x1028603079a2a0100
]
private def cert32 : Certificate := ⟨8, 8, 255, 63, 51, 54, [0x90d04858215e10ab08530415020a0104b, 0xa2f8516c28ac13e809f384f8c27bc121f, 0xc120607c2e5017240b8f85a4c2d1c168a, 0xddc06b8035b81ad70d2b8694c31c61828, 0x101a080bc40561d8c0ec38760c37821bbd, 0x17c9890ac484c2422112f8896c41322090, 0x186f0c19c60c2303318190beac5f4a2f99, 0x18ff0c6606324317a18bb8c5d86220310a, 0x1c850dc286b4234fa1a4e0d25c64ec31ff, 0x1e6a0f34c763a3b1c1d1f8e7907220390b, 0x202110024800840031ef38f6687b283cd9, 0x22a51138489b844db215890ab08156408f, 0x69bc34ddda6ecd375240711aa08d4646a2, 0x69c034dfda6fcd37d69be34deda6f4d379, 0x69c434e1da70cd38569c234e0da704d381, 0x69c834e3da71cd38d69c634e2da714d389, 0x69cc34e5da72cd39569ca34e4da724d391, 0x6a06b5031a7ecd3f469f9b4fc9a7e2d3f0, 0x6a0bb5059a828d4136a0935045a81ed40e, 0x9eee4f76a7bb2d41f6a0eb506da834d418, 0x9f33cf9967cc53e3f9f00cf7fe7bf93dfb, 0x13e83], c_32_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close32 : Refutes (483585, 1023648, []) :=
  check_sound (c := cert32) (by decide +kernel)
private def c_33_0 : List Nat := [
  0x754a5080800a60909009e9ba3a19f070a0c09a70a0009b30900099392b20900099293b10900099190b009009091af09009091969d9ea4999a949507090b5307,
  0x5395206009091969d9ea4999a949536383a760500959e9c9391a37c070a0908030205a85e060300959e9a7c969190070a09080205035d0300979290a39a980a,
  0x868280a39fa18b9c9391a07ea49e9d030a0759570506523b20784b08290906009c93969190a39a986c6a2709008588838682958b59571d0800a19e9ba0800a07,
  0x4255665f6402175729284b02009c93969190a39a98086664170c009495a4160b0b009a99a49e9d969190181a640b00a19ba49e9da07d0a07191a480800858883,
  0x7d8b9594848a83a187a07fa49a99979290070a0306080b0c02464348ac1c26ad5c104f32ae7202007d9c93969190957ca39a98838682a49da19e9ba07e0a07ab,
  0x3b397806008a7f7d867e02a098a39ba1959c93919792909e8d9a87968805440b4a0362372f1910772b73722d0e610300a0a3a19fa2880b621b63030080887e86,
  0x8a7f7d867e029f9e9ba1a295a39897929096889a8d440b4a05033b392e06632b170772612c03009e879c93969190a39a980f7371310700a39fa19e9b9c9391,
  0x939ca19587979290a39a98023533730b100d651708a90a0800818f80887d9e895147140a00a0a288a3a19f0562633b0800909196999aa494959d9e3430327107,
  0xb44470c054950070d4e14007e8a7f028e81808f7d8688464305510d4d074a0c14009091969d9ea4999a94953c3e40790d009d9ea494952629090c009b9e9f91,
  0x958d848a83073335730844470c2b5bae1601180800adac1800858280887d94147c58450101007e7d83868294147cab425501160086887d8a7e8f8002818e7f14,
  0x809092978c959e9ba17e8a7f8e81084e4a0d3f2409227a19470a131a08009e96869a8c2460231a00958ba08f051d750619009e9ba3a19f9c93917e860280887d,
  0x91937f9f8e9b9ca29d147c8c848a83818f80029ea18da38b0833356e4c73070c5b6904255a511b1f052e21aa04008e7f818f80958d4e512b1b00899a027d88,
  0xa19f9c02818f80968ea39a980833356e040305516d3d04007d867e8a7f808f8102a29a98a39fa08e9589a18797929003510d4a07440e31703d417a6f12106505,
  0x7ea19b8386829792908c0280887d9e9a8b968f08044e4a0e0c091628566b0b23471f1e740400818e027f8a7e958c96909c9391a39a984e4a22797b3d0e009e9b,
  0xab08075b0c4403050b510d6f15651713a96d0f0500818e7f8a7e838682a19b9792900280887d8c9e9a8b968f164e4a0c0956280b6b47231f1e740800818e7f8a,
  0x27f8a7e9e8c0508074e4a24090500848a8302818f80a19e9ba0048e05165b0c03510d3f6f0800848a837e867d02818f80a004a1979290a3989a89968e9e8716,
  0x908070c5b682a6931721bae01180100a19e9ba0048e08070d3f6f0900818e7f8a7ea19e9b958c0597929080887d029a894e4a0d3f22197a470a131a0800818e,
  0x9c9ba19a8b98a30407a090929705951d0c067768371e2c2878672d05000807070001050e080002818f800951010301008483a0a19fa28aa39a98979290040205,
  0x6870208a3110300037d888002470200098e0607a270060004059fa1a3410900068e0704a06f0400050d060003808f8102510500030503008d089e8a969193,
  0x989aa3310400048905029a1302000704909297650400038702089e0f030003070409a90300020b090004890205a11504000789050295120700090191939c7b07,
  0x3028e0104966d01000608
]
private def cert33 : Certificate := ⟨8, 8, 255, 63, 77, 44, [0x135609a8c4bb425d512ea097444b9825cb, 0x13f089f784fb427d5135a89acc4d6026ad, 0x14170a0b45048281214078a02c500c27e3, 0x143a8a1c850dc286914340a0d850682831, 0x14548a2945138288c14438a20c50fc2877, 0x14780a32c519228c614610a2f4515c28ac, 0x14990a4c45250290214800a3f451f428f9, 0x14ad8a56052aa295414a58a4e852702935, 0x67ffb3f9d9fcccfe167eb33f559fa0295d, 0x682d34141a07ed03e681db40b1a018d00b, 0x685eb42c9a162d0ac6843b4219a0d8d05b, 0x68d1b4679a2d0d16268743439da1c8d0c3, 0x6924b48fda41ad2086903b47bda3dad1e3, 0x696834b39a594d2c46942b4a01a4fed24b, 0x6988b4c31a616d306697e34b65a5a8d2d3, 0x69fdb4fe9a7f2d3f869fbb4cd1a65ed32e, 0x6a023500da804d40069ffb4ff9a7fad3fc, 0x6a063502da814d4096a043501da80cd405, 0x6a0a3504da824d4116a083503da81cd40d, 0x6a0e3506da834d4196a0c3505da82cd415, 0x9bdacdeca6f6137ab6a103507da83cd41d, 0x9f5acfaca7d293e929f47cfa3a703937dd, 0x4faf27d773eb8], c_33_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close33 : Refutes (483585, 2072224, []) :=
  check_sound (c := cert33) (by decide +kernel)
private def c_34_0 : List Nat := [
  0xb1aca6b2adaba482a7a5bcb9b666672525009e8c858296808b89aa84b5974e47217b00b1aca6b2adaba485a7a5bcb9b67a7b3a7a008190808a88a483c84040,
  0xb3b5b7ae85a8b992b1acaba481a6a5c37a38167c1761c0c1670088908192b0918c8a85a2839d9ba4878296808b89aa84424a40c0140e48697a47d07bd125d266,
  0xb991a881a4acaeb7b5b3beaa898b80968297b0888f838a908c9b4a42666714c83e204761161910631117731100b1aca6b2adaba481a7a5bcb9b661621b6100be,
  0x85839ba6a511163f20251e2124681f226d160092b0afb3bfb5b4bdb7aeaca4a8a6bebabcb9b6bb838190a9a71440612e191a5d63321b5c1600a5a69e8485b192,
  0x7a38397c3a192e6f6e321600ae85839ba8a4beb5b3176c2f1900b1aca6b2adaba483a7a5bcb9b67071311700818f808988aab0beb5b3b7aeaca482a895b997b1,
  0xa6a5b995164e1117402f29c0720e2a3f19651f19008f89828190808a88aa83b5953f421e1900b3b5b4b7aeaca4a6b9b6bfb0afbda8bb85839ba9a7bebcba1116,
  0x11164e19271ac0cfc23ec41dc53fc66110c7100085aa8b8c809e84b09a164e11c327c0c21a00858b8c9ebeb3b5b7aeaca483a8b0919a818f808988aab1848296,
  0x2711337950340c4f1100b1aca6b2adaba484a7a5bcb9b67778341100b9b6bebcba10b7aeaca480a8a60b0c570b00849e8c8b859aa4b095818f808988aa82b591,
  0x8088a8a4c8c93eca1dcbcc11642b5ececd040b4356095012440400808bad86849fa7a4bc108d4f76040400b09ab5b3b7aca6aea8b9b6bebcba10ad84808ba7a4,
  0x49130400b2adaba4a5b3bfb5b410bba7bd83808aa9a8bebcba0b56090a4b4c3211008f89959f829896aab09c86a3949387b2adaba7a5beb5b310848bba91ae81,
  0x140c000408040010babcbea8a98a8083bda7bbafb0bfb6b9a6a4acaeb7b4b5b3172f30721131084b4c0c0800bfb010819088839b808c8aa985af922e04110841,
  0x808ba9a8050b56090a4611605a062c5f740f28520f00a5a687a4abacb1b8b9bfb4b5afb03b3c3d7f1100b0108ed305050081949085a2839d9baa87b092045b6b,
  0xa3a6a5bd85808ca9a8b4a1050b56095707060a115a60460f706a592d157d55350f008e909d8388bfa7a4abadb210b5be9c81949386a3a09fa587b391b49abd84,
  0xb2adaba4a7a5bfb5b41091af92849e808c8ba98540c00c050b560a0f0d134d0f00bfa7adb2b5beaeb78e10b99388acaba4a29b839d819490b89cb392b18786,
  0x878188af9abba7bd84808ba9a8ba910fc00c11050b56090a0d5a4546265152120a00a5a7a4abadb210b4b5bf91af92849e808c8ba9850c050b560ac00d134d0d,
  0xba839d94908eacaba4b099829881938faab5b9108db18786a3a6a5040ac83e0b43560957441c5b06077f235802037d0200b2adaba4a5beb3bfb5b410839d9490,
  0x24807000602c306000403c1060003c00400c80b03030092baa4a88c808502ae888110b3b5bea5a7abadb243535609445418030089b2ada7b3b7ae8088a8bebc,
  0x27a05000587aa9b9d83a285066b04000387aa9fa084a3860575030008910403b00e03000587aa9094819d83065b080006080600070505000685a48a8c809b83,
  0x102a10403b937010005a6a885a402acaeb77c02000504b3b5be38050006a5a686a401abacb17e0100038d1007b001010003a10504b536060004
]
private def cert34 : Certificate := ⟨8, 8, 255, 63, 54, 62, [0x906842bc215610a6082b8415020a0104b, 0x9f184f8427bc13dd090f84868242e1216, 0xa300517c28b614590a2b0515427d013e7, 0xc0f85ca02e48171f0b4985a382d16168a, 0xd6d86b5c35ac1a570d298638c30501824, 0xec20760c3af41bc00dde06ee035c01adc, 0x112d88264412a20941017880ac3b181d87, 0x17d28be645f26259512c78961444be225c, 0x18850c19c6084304018198c0c85f562faa, 0x18ff8c7f86330319718c30c6106220310f, 0x1a7d0d270692e3286193b8c9d8641c320c, 0x1b848dc146e0835fa1afc0d6846b40359c, 0x1e6c8f35079a63a3f1cf20e4407216390a, 0x20018f7cc7be23de71ef20f6687b2a3d94, 0x215610aac81e840ab20531023c80124004, 0x69ba920388d44454a22709137089b642b1, 0x69beb4df1a6f6d37a69bcb4de1a6eed376, 0x69c2b4e11a706d38269c0b4e01a6fed37e, 0x69c6b4e31a716d38a69c4b4e21a70ed386, 0x69cab4e51a726d39269c8b4e41a71ed38e, 0x69fa34fcda7e4d3f169f834e61a72ed396, 0x6a08b5041a81ed40e6a06b5031a7ecd3f5, 0x6a0cb5061a82ed4166a0ab5051a826d412, 0x9ebb35081a83ed41e6a0eb5071a836d41a, 0x9ecc4f60a7b013d7e9ebd4f5e67af13d77, 0x9effcf7727b4f3da59ed14f67e7b3b3d9a, 0x4f8827c093e02], c_34_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close34 : Refutes (746529, 2072224, []) :=
  check_sound (c := cert34) (by decide +kernel)
private def c_35_0 : List Nat := [
  0x7c688065716f896a4b121536aaa1a7a8a936009d979699929089678d7c9a7a946a68808b8a1a1316194d1714504b0095918c94908f89678b8a9c9a984c4b1a1a,
  0x886985848e6c86977c677d6678748a6b1815572a27163f3f009777937c6674656e6d89670e2a0d15a12d4c0094908b95918f896a8c8a9c9a985d5e2a2a007a93,
  0x688b8a1a194d2d9e0a3013141c513f006674656e6d8967a12d2d0083716a7b7069756f8e68977c93776674656e6d8967393336304c3f1a162a0da12d36007e93,
  0x6c937f7a97816984677d7b8a6b3f3044124d1d131f48480094908b95918f89688c8a9c9a985152234d009d969992678d766675656f6d8e979a7a937f94908f89,
  0x896a8d7c9a77946766748b8a3f14374c152a295f170f411700939d979699929089688d7f9a7a9469677b8b8a124d1d22531e144a140075656f6d68886679788e,
  0x1e0094908b95918f89698c8a9c9a985a5b2517007e6a876882808e6c93977a363f184817164f12134d160097937c16152a1600688065716f8e939d9796999290,
  0x7f94908b95918f89688c8a9c9a980b301c1d5152230b0094908b95918f89668c8a9c9a9845461111009d96979992698d94908f89668b8a9a769e17240b5c450c,
  0x7093d0c008a8b83696a94779a768d668990929996979d8e6f716580687f936d75676e7436162e1e0aa12f1c37110b0e10470c0f550b00766675656f6d8e9397,
  0x68656f8c89170c073e03083d025658052543591c2138090097969d9c9b95918f89658c8a07093d0700937692666d8d97969d9c9b95918f89658c8a0aa1111031,
  0x937f9d96979992688d94908f896b8b8a9a810b170c090401431c4d221f5361200e009992908d8f728885948b97739a98826679758e6c956b69848a937f9c8191,
  0x68826679758e6c0b0e24073a0c32191a1418430f0088796c7d6678748e6b7e93739d97969267656e8d890b170c0e444018041a0719350e007372826679758e6c,
  0x658c677d78747268826679758e979a73946c6b888b8a0e240b073e3a080c3d0f40030210430506600f0093977f1c1d4d10006e7b67898d706569929d9796937e,
  0x10f2c03286202273c0100948f8a999290896b8d8b9d979661632b0f0073937668826679758e6c0b0e0fa1a7040a10430e00969d99909269708d9c9895918f89,
  0x838e6c9a729386926a65718d899d9796010b073e0e5754030f262a3b290400738884876985838e6c939c989a95918f896b8c729786946a65718b8a0e0b045754,
  0x899d9c9b0b0e01073e080402491835341b0100989c8c8f9195738d65899092999a9772946c6b888b8a010b073e0406083d0503026002008b90996b8884876985,
  0x79788e6c57441e0c05008d9299989c8c65029195979a7394908f01896c8b8a073e083d050664040001ab020099908b9a9869847d7b8e6b937e928d9167656e8c,
  0x6a876882808e6c9d979692026965708d8907040503544f0924103a0300728b90999a938692026a65718d899d97960405073e030f262a3b2903006985846b8866,
  0x3677b65706e8e693933040400688e6d6f6575660304300504006c89808268876a0177934c119e9f0d4ea005006c89808268876a017c937a4b12154e04008583,
  0x30001688e6d6f657566033001000204033f050001678e6d6e657466032e0200040101001e010100026c8975796682680176930aa6422da2a5a3a4010083716a,
  0x3047a02019713010004014d0400017a0502931204000501020414
]
private def cert35 : Certificate := ⟨8, 8, 255, 63, 53, 54, [0x90d04858215e10ab08530415020a0104b, 0xb450517c28b6145609f384f8c27bc121f, 0xc71860a03048181f0b9405c902e3e168e, 0xde086ef435c01adc0d6b8697034ae1a53, 0x104c882544120202f10158761c3b061bc4, 0x17d58be945f322f9312130908844be225b, 0x18bb0c440621430de186e8c19c60ca3033, 0x1a7d0d3d469383497193d0c9dc63fe3198, 0x1cef8e4407216390a1b850d6846b363555, 0x1ef38f6687b283cd91e6a0f34c747e39e4, 0x207c102ac814c408f20211002480084003, 0x22a51138489b844db215890ab0855640f9, 0x69bc34ddda6ecd375240711aa08d4646a2, 0x69c034dfda6fcd37d69be34deda6f4d379, 0x69c434e1da70cd38569c234e0da704d381, 0x69c834e3da71cd38d69c634e2da714d389, 0x69cc34e5da72cd39569ca34e4da724d391, 0x6a06b5031a7ecd3f469f9b4fc9a7e2d3f0, 0x6a0bb5059a828d4136a0935045a81ed40e, 0x9edd4f6e27b6ed41f6a0eb506da834d418, 0x9f204f8767bcb3de39ef04f77a7bb73dd9, 0x4f9867c8b3e43], c_35_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close35 : Refutes (746529, 1029792, []) :=
  check_sound (c := cert35) (by decide +kernel)
private def c_36_0 : List Nat := [
  0x7c688065716f896a4b121536aaa1a7a8a936009d979699929089678d7c9a7a946a68808b8a1a1316194d1714504b0095918c94908f89678b8a9c9a984c4b1a1a,
  0x886985848e6c86977c677d6678748a6b1815572a27163f3f009777937c6674656e6d89670e2a0d15a12d4c0094908b95918f896a8c8a9c9a985d5e2a2a007a93,
  0x688b8a1a194d2d9e0a3013141c513f006674656e6d8967a12d2d0083716a7b7069756f8e68977c93776674656e6d8967393336304c3f1a162a0da12d36007e93,
  0x6c937f7a97816984677d7b8a6b3f3044124d1d131f48480094908b95918f89688c8a9c9a985152234d009d969992678d766675656f6d8e979a7a937f94908f89,
  0x896a8d7c9a77946766748b8a3f14374c152a295f170f411700939d979699929089688d7f9a7a9469677b8b8a124d1d22531e144a140075656f6d68886679788e,
  0x1e0094908b95918f89698c8a9c9a985a5b2517007e6a876882808e6c93977a363f184817164f12134d160097937c16152a1600688065716f8e939d9796999290,
  0x7f94908b95918f89688c8a9c9a980b301c1d5152230b0094908b95918f89668c8a9c9a9845461111009d96979992698d94908f89668b8a9a769e17240b5c450c,
  0x7093d0c008a8b83696a94779a768d668990929996979d8e6f716580687f936d75676e7436162e1e0aa12f1c37110b0e10470c0f550b00766675656f6d8e9397,
  0x68656f8c89170c073e03083d025658052543591c2138090097969d9c9b95918f89658c8a07093d0700937692666d8d97969d9c9b95918f89658c8a0aa1111031,
  0x937f9d96979992688d94908f896b8b8a9a810b170c090401431c4d221f5361200e009992908d8f728885948b97739a98826679758e6c956b69848a937f9c8191,
  0x68826679758e6c0b0e24073a0c32191a1418430f0088796c7d6678748e6b7e93739d97969267656e8d890b170c0e444018041a0719350e007372826679758e6c,
  0x658c677d78747268826679758e979a73946c6b888b8a0e240b073e3a080c3d0f40030210430506600f0093977f1c1d4d10006e7b67898d706569929d9796937e,
  0x10f2c03286202273c0100948f8a999290896b8d8b9d979661632b0f0073937668826679758e6c0b0e0fa1a7040a10430e00969d99909269708d9c9895918f89,
  0x838e6c9a729386926a65718d899d9796010b073e0e5754030f262a3b290400738884876985838e6c939c989a95918f896b8c729786946a65718b8a0e0b045754,
  0x899d9c9b0b0e01073e080402491835341b0100989c8c8f9195738d65899092999a9772946c6b888b8a010b073e0406083d0503026002008b90996b8884876985,
  0x79788e6c57441e0c05008d9299989c8c65029195979a7394908f01896c8b8a073e083d050664040001ab020099908b9a9869847d7b8e6b937e928d9167656e8c,
  0x6a876882808e6c9d979692026965708d8907040503544f0924103a0300728b90999a938692026a65718d899d97960405073e030f262a3b2903006985846b8866,
  0x3677b65706e8e693933040400688e6d6f6575660304300504006c89808268876a0177934c119e9f0d4ea005006c89808268876a017c937a4b12154e04008583,
  0x30001688e6d6f657566033001000204033f050001678e6d6e657466032e0200040101001e010100026c8975796682680176930aa6422da2a5a3a4010083716a,
  0x3047a02019713010004014d0400017a0502931204000501020414
]
private def cert36 : Certificate := ⟨8, 8, 255, 63, 53, 54, [0x90d04858215e10ab08530415020a0104b, 0xb450517c28b6145609f384f8c27bc121f, 0xc71860a03048181f0b9405c902e3e168e, 0xde086ef435c01adc0d6b8697034ae1a53, 0x104c882544120202f10158761c3b061bc4, 0x17d58be945f322f9312130908844be225b, 0x18bb0c440621430de186e8c19c60ca3033, 0x1a7d0d3d469383497193d0c9dc63fe3198, 0x1cef8e4407216390a1b850d6846b363555, 0x1ef38f6687b283cd91e6a0f34c747e39e4, 0x207c102ac814c408f20211002480084003, 0x22a51138489b844db215890ab0855640f9, 0x69bc34ddda6ecd375240711aa08d4646a2, 0x69c034dfda6fcd37d69be34deda6f4d379, 0x69c434e1da70cd38569c234e0da704d381, 0x69c834e3da71cd38d69c634e2da714d389, 0x69cc34e5da72cd39569ca34e4da724d391, 0x6a06b5031a7ecd3f469f9b4fc9a7e2d3f0, 0x6a0bb5059a828d4136a0935045a81ed40e, 0x9ec94f6427b1ed41f6a0eb506da834d418, 0x9f0c4f7d67b7b3dbb9edc4f6da7b673db1, 0x4f8e67c3b3e1b], c_36_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close36 : Refutes (746529, 1046176, []) :=
  check_sound (c := cert36) (by decide +kernel)
private def c_37_0 : List Nat := [
  0x76787b727428292b562800796d6c74717a7875706b6a57282a5628006f69521f1f006a6b7076787b72746c6d798a53212352520074717a7875706b6a2022528a,
  0x7d024521203a2b002a2b2a007a757b7876796d6c04053c2b00706b6a293b2a0029892900296b6a8829006a6b8729005a655b675d37361f28001f281f006a6b70,
  0x400d031d35551e030071627b747279590c11313700605e5b6359323e862c8536005b655a843232005d675a7578766d6c6f5860655f7b727a7471795b3704053c,
  0x7a78757059291012301d0078757a7471705b292220390c00585f6075787671635961645e72626f5c7a5b655a796d6c7b68282a7d02451f04052b32360c372e31,
  0x73585f6e627c5e796378767b7472705b282a7d80028145828303293d01480a410c1d1e114b23213901005b705974727b787679631d0c292c3021134b1e007471,
  0x2f21204a07094603006f582a7d02020074717a7875705f0608460a0062606361645e74686f7a66706b6a796d6c7b7876010b3f401b141554552703006f606577,
  0x750118160b03424e0c3f4014151c555425010074725b63597a757b787679600a02072f22234a0c0075626f5b63597a71796074727b7876705f010b1618030a02,
  0x6a7b7472017e2a282f4014151c5554250f007a62796d6c74727b7876706b6a7e2a280f4d11134c030072747b6a6b706c6d796878667a6f5e64616360655f6271,
  0x921204a1500757159635b61645e6f7a6665796d6c74687b7876706b6a017e2a032f281618400f14154e551b27540f005b635961645e6f7a667868796d6c706b,
  0x757a7471706b6a017f2a28181650010076787b60795f70757a59635b7174017e2a281816032f0f0a150c2223464a0901005f706578767b727a747179600a434e,
  0x78750a4415220a00626f0b0c0b006a6b7076787b72746c6d790c4d11134c0c0074717a7875706b6a10124c0c00796d6c0178767b7472706b6a51191750030078,
  0x70600228030b2f0a170c444722070949070059635b787660657b727a747179015f0228030b2f0a190c420706470a007b727a7471796521204f0c005f6560017a,
  0x2654060078767b7472706b6a27255406005b635972747170607a757b78767901650228030b2f0a170c0706084922234f020059635b6579015f7a7574727b7876,
  0xb00705b29390a007a757b787679016522234f0900686f1a06060003280800030703005e6461020b40070700666f140607006a6b7075787a71746c6d79065524,
  0xc090b8309000c120f820c000c0f12810c00097e1200097d0f00090b800c00097f0b00082a0900796d6c01510c090a0b280707007a757b787679015a040538,
  0x5e646102037b727a7471655a5b5979637662520640071f052b2120332d1d4b0e05005e64610209726274717a757b78760879595206400732360a0d1004053105,
  0x1035f6560024501005201010072747b63790875787a5a655b01765e646102064005222334041d1e4b110100
]
private def cert37 : Certificate := ⟨8, 8, 255, 63, 67, 47, [0x13c609e204f0c26b21358099c04b9825cb, 0x141589ef44f7027b413d989ec44f60278e, 0x14548a2945146287514348a0cc5062282d, 0x147b8a348519628c914630a308517a28ab, 0x14a90a4dc526a293114978a3fc51fa28f9, 0x67fab3f7d9fb8cfdb67ed0a56852b02954, 0x6815b406da018d00a6804b4021a00ecffe, 0x6861b42eda16cd0976847b4219a09ed046, 0x68863441da1fcd0e86872b4391a1c6d0df, 0x693fb4921a47ed2106903b4741a256d122, 0x69fbb4cdda65cd3146985b4b71a5a6d288, 0x69ffb4ff9a7fad3fc69fdb4fe9a7f2d3f8, 0x6a04b5021a80ed4066a023500da804d400, 0x6a0935045a820d40f6a0735035a818d40a, 0x6a0d35065a830d4176a0b35055a828d413, 0x9f754fba67d8f3ea56a103507da83ad41b, 0x9f884fc367df13ef69f7acfbce7de13eed, 0x13f11], c_37_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close37 : Refutes (746529, 1033648, []) :=
  check_sound (c := cert37) (by decide +kernel)
private def c_38_0 : List Nat := [
  0x433e180c0082808b898788817f0a2f32610b00797b848a8b8c85867c7d2e3133600a00787a7f87898b8082080b91470800797b848a8b8c85867c7d070a0c4807,
  0x8353541b020088817f82867d647e7978080709498f8d020301500100797b848386897d82647f7a780708098e4805010251090069776870658a7108070a0b443f,
  0x8c7d7c8b82806870666e658a730807191a3c3f3b2109006a6c8c7d7c88817f8b89876870666e658a730c014f08070219563f3c1d3e3b2103007e797f7a788986,
  0x6209007d89757a722a2d5708007f81888a8b8c808287892825295a03006c6a8b8280847b798c86856870666e658a7307080c01034f1a3b3e09551c3f3c210100,
  0x2c2b5808008974887709235f0c008c85898386847b797d73887f01697667827481770b0a2726205a601f1e61084209225e0800797b848a8b8c85867c7d343739,
  0x7d7c88817f8b898766656b6e6a8a640302901924563c4c1d3b4b060c008c7c7d847b7989837388817f016976678682757e72030a0b0859241e6030611f5a0c42,
  0x817f09353863080003656e66013d0300036672670141040070016977688b808288817f71897466656b6e6a8764030840450c091a153b4b6317233a4a0403008c,
  0x68656c706a7d826d88697f7a7889640c09404f070d0e46510505006c706a7d82896d7f7a780c4f0d0e0f510c007d8289717f7a78141517540c0082808b898788,
  0x6f4509080562366315021910565b1301006f040386767e797b848271808b7d0514021a1511555c12050083897f81887d8286717e797809366305141516530500,
  0x10b0400020380828b1a02000103040202008c7c7d888170896f82757f7a780a0219105652132b5d020001697768847b79868382718c7c7d88817f7a76890403,
  0x40102797b84550100010385868c1c010001037c7d8c19040005040106010068656c706a8a643f4e060600010a010002657068043e0400026a706c044d0500
]
private def cert38 : Certificate := ⟨8, 8, 255, 63, 40, 38, [0x135609a8c4bb225d812eb097544ba225cc, 0x13ea89db44ecc2761135b89ad44d6626b0, 0x14098a048501e280b140309f844fbc27da, 0x14390a1b850d22836141a0a0c4505a2824, 0x14570a2b0515228a5144e0a22851062876, 0x149a8a4c4525028c914630a308517a28b0, 0x14ae8a56c52b0295414a58a4f052742938, 0x67f3b3f999fcacfd667eab3f519fa6295f, 0x68463421da102d05b682d34165a07ed00c, 0x68b13430da184d0c16858b42c1a15ed09a, 0x691fb48eda436d20d69043481da3ccd163, 0x6988b4c19a5fed2d4696234b01a526d285, 0x69fdb4fe9a7f2d3f869fbb4d09a668d31f, 0x6a023500da804d4016a0034ff9a7fad3fc, 0x6a063502da814d4096a043501da80cd405, 0x6a0a3504da824d4116a083503da81cd40d, 0x6a0e3506da834d4196a0c3505da82cd415, 0x9f4b4dee66f6537ab6a103507da83cd41d, 0x13eb8], c_38_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close38 : Refutes (483585, 2086560, []) :=
  check_sound (c := cert38) (by decide +kernel)
private def c_39_0 : List Nat := [
  0xcf92c570e21a07016eb55e8cd980e9dba00e95aaf5e802ad6e9d005bbd89af76a03bfbee03bd8afebb80ef5ec79ee03bd6abe3b80ab5bbf7,
  0xb322d509f4a74ba3243ead7b008d72b8416015ec64cfa34e5cd66d1e4692208015ec64cfa34e5cd66d1636721070166d690a1c280cd974e8,
  0x2d76e702c00b5cbbbcb002d62bee2c02bd8da58059912e94a9f466b5661756b02598886c6c280b34361b186c04b953e94eb3235307204d80,
  0xe60d432a02ddec576fe8cfa70e32854940280245a0b871e89d4a7ca96c5d062da811c0192c572cd0b002dccb002d870722c00b60c3c4b00,
  0x8634bc21a034d9b58af5bad56fd02240692810470e019b1e0b543258ae54c8d844805bad5745dcd7ee64b15df1222fc880bf77463c38af5b,
  0xd17eee4b15ed4806b8486142cb3c0408062bd6eb55d36acbd762448097267d19b8e42e6e0c180c18f15eb76a866bf73258ae503951c4c7bf,
  0xc57ad894ca238a015ec64cfa34e5cd66d2554ae309018f0e8bf74162bd6c1a241144000420180383410201368cf6e0810097464e3c21735c,
  0x6d85eb362c04d9d3c1e8c7842cca792c57b40aa51932e94ab341c876c58332142631d58bc60b017eee8c78715eb6253a98e2405fb99b1e0,
  0xa0008a080024aa7300b20200085c38f40602001cb94227d29d9c581901cab070102000258080d404080b22e40397464eb026d681013e8cd,
  0x10083b77b1450200082c18f3210200082b97f31f0800088af6324402002540406d1d0200205af632460800089
]
private def cert39 : Certificate := ⟨7, 7, 127, 63, 59, 36, [0x135b89ad84d6426a312ec897544b9825cb, 0x141209ee84f6c27b113d809e204f0c277f, 0x14528a28c5138283814198a0c4505a282b, 0x147c8a3dc51e028d214580a2bc515628a9, 0x14ac0a55052a4294b14820a40c51fe28fd, 0x6805b40199fbecfde67ec8a57c52bc295a, 0x6873342eda174d0976847b4219a036d00c, 0x690c34841a40ed17368b5b4589a1d0d0e7, 0x69fbb4cfda66ed2e4696e34a41a510d27f, 0x6a0134ffda7fcd3fd69fe34fe9a7f2d3f8, 0x6a07b5039a81ad40c6a0535021a80cd403, 0x6a0bb5059a82ad4146a09b5049a822d410, 0x6a0fb5079a83ad41c6a0db5069a832d418, 0x9f564faa67d4f3ea49f404f97a7c78d420, 0x9f75cfba27d953ec99f634fad27d653eaf, 0x4fbca7de33eee], c_39_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close39 : Refutes (746529, 2090416, []) :=
  check_sound (c := cert39) (by decide +kernel)
private def c_40_0 : List Nat := [
  0xec038013d04801372df31202ddce42405fc1beddcc3934086acc20801b34e6d57aeefc17c30769c02080187268cfa7763cbb77890c21a86,
  0xbfbf76dc372deccb884301210d1f801cd840176f6abf837e8c9875cdd9971061015a04610989b0803767d9a73081278e876003669cdaa686,
  0x45c4380b7730e6d3b3165bb7b56dddbefe040962a14710580d3829e1b96f662dd971eabd7458a763473c1403767d9a736abd74f1d821c060,
  0xd1930eccdbb4e7d57ae87146a10b2e623234914680c372decc5bb2e3d57aec0367208a013aa4bd382c68c987662dd971840e2960b325e321,
  0xd99714fb53b5d9081c51a846c6b22e61f84019716cd39b464c25d3a9926005bb987369d98b2ddbdab6eedf7f02657213a98e5c05fdf832d8,
  0x5a241036e0806ec7b32e2d530a135c1c062cbb2eded546b50d382561b96c3080ad04b6040c0b802026cca35a86594b5b0204037e0bfa3261,
  0xd39c168c9841a85524180045c1800336ccf08bc100cb8826ccdbb4e7d53030802143822a5970101326d6a39345bb97f06fd32b0d07af8936,
  0xb96c6042039d83000ea82c1aaf5ddd9c26cd39ae05a431d3c2c3dc84000eb82098088500066569a11684000c2ddbdaa4030008c0501971ee,
  0x18297527015804002080806bb59716cd39b464c260b8b86851c60803002aa0f4e7dd971e1
]
private def cert40 : Certificate := ⟨7, 7, 127, 63, 36, 27, [0x135909ac04d5826aa1351897544ba225cc, 0x14198a0c4505a282b140309f784faa26b7, 0x14610a2f4515628a914528a28c5138287e, 0x14940a41051fe28fd147c8a3dc51e028c6, 0x14aa0a5485296293c149b8a4d45262292f, 0x6827b40fda056d00c67f38a57c52b42958, 0x68b1343f9a1d0d0976847b4219a0b6d050, 0x6969b4b39a520d27f69083481da340d19e, 0x699bb4cb9a638d3146985b4c19a5c8d2dc, 0x69ff34ff1a7f6d3fa69fcb4fe1a7eed33f, 0x6a04b5021a80cd4056a023500da804d3ff, 0x6a08b5041a81ed40e6a06b5031a816d40a, 0x6a0cb5061a82ed4166a0ab5051a826d412, 0x9bdab5081a83ed41e6a0eb5071a836d41a, 0x9f5b4fad67d65381c], c_40_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close40 : Refutes (483585, 2082224, []) :=
  check_sound (c := cert40) (by decide +kernel)
private def c_41_0 : List Nat := [
  0x5804053a962e5ec166dd5ad7f3ad041162c016ed61bd76c54a60c2acce029d4b172f60b36ead6bf99c932ae3300b76b0debb62a532859c66,
  0xa15c8e610020ca851a3af4a18087014ea58bb7b0dab756b5f0ccc389641805bb382f5cb15298610c83008f1a14a83897665e940ac0102b81,
  0x1202ddac37aed8a94ce1e78240081244400bf5aadbb382f5cb1529bf3e85f11016aed7c342fd6ab6ece0bd72c54a68903e2249c932ae0480,
  0xab5afb71e35b08016ece0bd70358a94c60e6c1c045a5124cc8cb038812ad8010c0030102027d72024480a752c5cbd82cdbab5af897a6cebc,
  0xa7531900182e61bd76fc1081538b0186ee0bd72fca2c55a89015c3079a2c408014ea58bb7b0dab6450227c20007101c053a96035ab786ede,
  0x4c519526d0200ba1ad61b76705eb96208d1e0822604021d18a223ce9162160b386ddabf295016224590504ca3512008652000854a790800,
  0xbd72c4a1839a05010e8c5116435cc16ed61bd76c41083862a0615303001ad5bc376f091e3420400222d187227478506f5cc16ecd894a8481,
  0x11168c39506fc2540c48148a4101010e8c5111e748bd7305bb21822a02c4a930a04043a3144479d22ddac37ae8608a80b12858289016ece0,
  0x1040c080ae183cbb1529e0b386ddabf5aa8a745cc3b06000820402b860f2f05cc37aedfad5451934ec100
]
private def cert41 : Certificate := ⟨7, 7, 127, 63, 41, 26, [0x13c609e204f0c26b2135809ab04d5425cc, 0x14348a0cc5062282d14158a0184faa278e, 0x147c8a3dc515628a914528a28c5118287e, 0x14aa0a548526e293514988a4bc51fe28fd, 0x681133ff99feacfd667ea33f4c52b42958, 0x6861b42c9a158d08f68433416da07ed02b, 0x693fb4841a40ed1ac68d1b45ada2c4d0e8, 0x69fbb4cdda65cd3146985b4b71a5a6d288, 0x69ffb4ff9a7fad3fc69fdb4fe9a7f2d3f8, 0x6a043501da80cd4056a023500da804d400, 0x6a0935045a81ed40e6a06b5031a816d40a, 0x6a0eb506da834d4186a0bb5059a828d413, 0x13ef79f7b4fbce7d9ed41f], c_41_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close41 : Refutes (483585, 1033648, []) :=
  check_sound (c := cert41) (by decide +kernel)
private def c_42_0 : List Nat := [
  0xa14abd8b5326dc183578e20b86009936e529f66b53ab4672c18347ae1a0254baf52b5ba7664499d9560f20b5600b33edd2a15e5ca1a396e5,
  0x9d52b5b952eb834c102a50600263080024b9388200092a46108002499780200912af84014a7d9ad4e749900c225060160c1802751ab52b5b,
  0x1224cea75accfa52a5d706c4a97600c052a16eb549d2641630c01807135f447ee9da3520ee81020063984ec1210802e4d980f2020402449,
  0xa16eb549d2641a38d058083345ac0a0013c8ae80a406140808f349850a024499d4eb599f4a54bae15b9d3ed8280a542dd6a93a4c83c81b05,
  0x1326dc0c1c300952ebd0a56e7d99126709541c42b0e02cd3b75aa57972848a56240469a4858b01224cea75accfa52a5d716d4c9b682c052,
  0x66080529f66b5309568ce0254bb204002019936e1402000820201dc47579102000410100f61c07d11fcc9b71cc27608885420ca28169c302,
  0x182033a8d564040020952b5b3008002094295b2c0c002035ec5a
]
private def cert42 : Certificate := ⟨7, 7, 127, 63, 38, 22, [0x13c409e184efe26b2135809aa84d4625cc, 0x14198a0c4505a282b141209ec44f1c278c, 0x147f8a3f451f228f714780a348517a289c, 0x14ad0a56052a82952149b8a4d45262292f, 0x6873b430da11ed086680db4031a00ccfdf, 0x6969b4899a430d2106903b45ada2c4d0e8, 0x69fbb4cdda65cd3146985b4bc9a5c8d2dc, 0x6a0034ffda7fcd3fd69fe34fe9a7f2d3f8, 0x6a0635029a812d4086a0335011a806d402, 0x6a0a3504da824d4116a083503da81cd40d, 0x6a0e3506da834d4196a0c3505da82cd415, 0x9fb2cfd8a7db13e946a103507da83cd41d, 0x9ff44fdb27ed73f68], c_42_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close42 : Refutes (746529, 2065840, []) :=
  check_sound (c := cert42) (by decide +kernel)
private def c_43_0 : List Nat := [
  0xc21686013e656a74294e96102875a140479152bd8b356b49941048a581004f9b629d1a53a5993675b1b011e454af62cd5ad265193c7da99,
  0x2038632140283b80ea9c3971a2d699627cda92239b381da884e519952cd04807701e41752a1a75048400a8f0286561c04f9b629d1a53a584,
  0x26ccb98681c04b9d4a64fad5208932d8d1b143180d015a9d0a904d9c122863012025cea5367d8a34ebd9223c6b218025cea5327d6a14ead9,
  0x8f22a4fa729ccb8d14286582010302bc0801178400111a2dd10022c6b8200529d31dc0753e1cb8d16b50b14e8d4911cc9b12d8d5b0e34427,
  0xa74294e96210a370240479152bd8b356b4994812a66e20002071e4546210001140c0011808007020403a82f1f3f5ca008100042050d68080,
  0x805d030551481000428100043040005e447a1d501012820185524479f36c53a34a74b10245b74491c01013e656
]
private def cert43 : Certificate := ⟨7, 7, 127, 63, 30, 34, [0x135909ac04d5826aa1351897544ba225cc, 0x141b8a0cc5062282d14158a0184d6e26b6, 0x14558a2a4514a28a314390a1b850d22838, 0x14a58a4f052762937149a8a4c4525e2928, 0x67f3b3f5852be295e14ad0a56052a82952, 0x68f634589a186d0976847b41ada0b6cffe, 0x699fb4cdda638d3146944349fda430d210, 0x6a0135001a7fad3fc69fdb4fe5a7f0d3f7, 0x6a07b5039a81ad40c6a05b501da80ad404, 0x6a0bb5059a82ad4146a09b5049a822d410, 0x6a0fb5079a83ad41c6a0db5069a832d418, 0x27d613eaf9f564e0726f6ad420], c_43_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close43 : Refutes (483585, 2090416, []) :=
  check_sound (c := cert43) (by decide +kernel)
private def c_44_0 : List Nat := [
  0x97526caa4e4b98080d199011e4579b2aa519d426493458b99665c0528d166caa946749890cc322e6589a0126650ab5abcfa32e698346d998,
  0x9b5a7d18b1a9034c1822506026caa946749890c1854a0c047915e4cca10e24ea350c870a9538204023c8a749cd7ad54d162e612230e1c056,
  0x911cc17040d73020080549d5a8cfa500b98265168301525569b2e94022496820101e3d7eee43e040c0d9b4a54080201b48036008087124cb,
  0x14387ab10b89115e1003880ddfb9032a6cb90fa4c48752756a33e9468a8108318355885c4ca2f0601fb77301c4d7c810890602243a1324d7,
  0x84080c82a0400134080027101c8142040027105d01440c00172fdbc48742649af22382400c22a582c1008b1a94a9b525d687124be913e8ce,
  0x404062c6a4d4080040e5cdac74100040e54da87020004061c492d0100ad3ea519c0e9468a04f9e6a08003
]
private def cert44 : Certificate := ⟨7, 7, 127, 63, 26, 33, [0x13d889adc4d6426b0135609aa84d4625cc, 0x144e0a0cc5062282d14158a0904f7427b6, 0x147c8a3dc51e028d214558a2a4514a28a3, 0x67ef8a56852b0295414a90a41051fe28fd, 0x685db425da11ed08668283413da036d00c, 0x694834a21a4fed248690c34841a40ed0e8, 0x69fcb4fe1a7eed337699734b91a5b8d2d3, 0x6a033500da804d3ff69ff34ff5a7f8d3fa, 0x6a08b5041a81ed40e6a06b5031a814d408, 0x6a0cb5061a82ed4166a0ab5051a826d412, 0x9f3235081a83ed41e6a0eb5071a836d41a, 0x27d513e86], c_44_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close44 : Refutes (746529, 2082224, []) :=
  check_sound (c := cert44) (by decide +kernel)
private def c_45_0 : List Nat := [
  0x971a26c2eb4720454519610091f7ad860be8947213505200a26c6caa47de1884c80228f2b6ec2086ab31a6f1c8516107,
  0x1669761401659b5140161834140821cc5026a3108508017e1401617bd1401607fc14015f83b1407a1e850328e2ae792f,
  0x7de2cd5c20046dd701381031b2aae791f7b28e20850d13c1040860c2eb728e215048114017914016aa78140169ab7140,
  0xa2f2840030adbb06830289b1b2a06b9e408b3590c00818a3c8908004208079f929b2f968821b4260a317080a26c6caa4,
  0x1010a49eb641003069b2f301003065
]
private def cert45 : Certificate := ⟨6, 6, 63, 63, 29, 21, [0x149b8a4d45262292f149409ac84d5826a3, 0x6847b4219a0b6295a14ac0a55052a4294b, 0x699bb4cb9a654d31c698a34c2da14ad097, 0x6a0735035a818d40b69fe34feda69ad33f, 0x6a0b35055a828d4136a0935045a820d40f, 0x6a0f35075a838d41b6a0d35065a830d417, 0x9f784fbb67dd53ee79f72cfb89a840d41f, 0x27f713fb79fda4fec67f5d3ef2], c_45_0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem close45 : Refutes (483585, 2065840, []) :=
  check_sound (c := cert45) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem closes : Batch keys :=
  batch_cons close0 (batch_cons close1 (batch_cons close2 (batch_cons close3 (batch_cons close4 (batch_cons close5 (batch_cons close6 (batch_cons close7 (batch_cons close8 (batch_cons close9 (batch_cons close10 (batch_cons close11 (batch_cons close12 (batch_cons close13 (batch_cons close14 (batch_cons close15 (batch_cons close16 (batch_cons close17 (batch_cons close18 (batch_cons close19 (batch_cons close20 (batch_cons close21 (batch_cons close22 (batch_cons close23 (batch_cons close24 (batch_cons close25 (batch_cons close26 (batch_cons close27 (batch_cons close28 (batch_cons close29 (batch_cons close30 (batch_cons close31 (batch_cons close32 (batch_cons close33 (batch_cons close34 (batch_cons close35 (batch_cons close36 (batch_cons close37 (batch_cons close38 (batch_cons close39 (batch_cons close40 (batch_cons close41 (batch_cons close42 (batch_cons close43 (batch_cons close44 (batch_cons close45 empty_batch)))))))))))))))))))))))))))))))))))))))))))))

end Cert_R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 :=
  Cert_R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4.closes
