import Target

open scoped List

private theorem depth3_bond_overlap (a b : ℕ)
    (h : (depth3aBulkSites a ∩ depth3aBulkSites b).Nonempty) :
    a ≤ b + 1 ∧ b ≤ a + 1 := by
  rcases h with ⟨x, hx⟩
  simp [depth3aBulkSites] at hx
  omega

private theorem depth3_point_overlap {a b : ℕ}
    (h : (({a} : Finset ℕ) ∩ depth3aBulkSites b).Nonempty) : a = b ∨ a = b + 1 := by
  rcases h with ⟨x, hx⟩
  have h := Finset.mem_inter.mp hx
  have hx' := Finset.mem_singleton.mp h.1
  simpa [depth3aBulkSites, hx'] using h.2

private theorem depth3_overlap_symm {a b : Finset ℕ} (h : (a ∩ b).Nonempty) :
    (b ∩ a).Nonempty := by simpa [Finset.inter_comm] using h

private theorem depth3_neighbor_overlap (j : ℕ) :
    (depth3aBulkSites j ∩ depth3aBulkSites (j + 1)).Nonempty := by
  exact ⟨j + 1, by simp [depth3aBulkSites]⟩

private theorem depth3_sublist_pair {l : List ℕ} (hs : l.Pairwise (· < ·))
    {a b : ℕ} (ha : a ∈ l) (hb : b ∈ l) (hab : a < b) : [a,b] <+ l := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    have hs' := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' := (List.mem_cons.mp hb).resolve_left (Nat.ne_of_gt hab)
      exact (List.singleton_sublist.mpr hb').cons_cons _
    · have hb' := (List.mem_cons.mp hb).resolve_left (by
        intro he
        subst b
        exact (Nat.not_lt_of_ge (Nat.le_of_lt (hs'.1 a ha'))) hab)
      exact (ih hs'.2 ha' hb').cons _

private theorem depth3_sublist_triple {l : List ℕ} (hs : l.Pairwise (· < ·))
    {a b c : ℕ} (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) (hab : a < b) (hbc : b < c) :
    [a,b,c] <+ l := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    have hs' := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' := (List.mem_cons.mp hb).resolve_left (Nat.ne_of_gt hab)
      have hc' := (List.mem_cons.mp hc).resolve_left (Nat.ne_of_gt (hab.trans hbc))
      exact (depth3_sublist_pair hs'.2 hb' hc' hbc).cons_cons _
    · have hxa := hs'.1 a ha'
      have hb' := (List.mem_cons.mp hb).resolve_left (Nat.ne_of_gt (hxa.trans hab))
      have hc' := (List.mem_cons.mp hc).resolve_left (Nat.ne_of_gt (hxa.trans (hab.trans hbc)))
      exact (ih hs'.2 ha' hb' hc').cons _

private theorem depth3_four_layers {gates : List (Finset ℕ)} {layers : ℕ}
    (hr : depth3aRunsIn gates layers)
    {a b c d : Finset ℕ} (hsub : [a,b,c,d] <+ gates)
    (hab : (a ∩ b).Nonempty) (hbc : (b ∩ c).Nonempty) (hcd : (c ∩ d).Nonempty) :
    4 ≤ layers := by
  obtain ⟨layer, hbound, horder⟩ := hr
  obtain ⟨idx, hmap, hsorted⟩ := List.sublist_eq_map_getElem hsub
  have hlen : idx.length = 4 := by
    simpa using (congrArg List.length hmap).symm
  let i (k : Fin 4) := idx[k.val]'(by omega)
  have hlt (j k : Fin 4) (hjk : j < k) : (i j).val < (i k).val :=
    hsorted.rel_getElem_of_lt (by omega) (by omega) hjk
  have hget (k : Fin 4) : gates.getD (i k).val ∅ = [a,b,c,d].getD k.val ∅ := by
    have e := congrArg (fun l : List (Finset ℕ) => l.getD k.val ∅) hmap.symm
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, i, hlen] using e
  have h01 := horder (i 1).val (i 1).isLt (i 0).val (hlt 0 1 (by decide)) (by
    rw [hget 0, hget 1]
    exact hab)
  have h12 := horder (i 2).val (i 2).isLt (i 1).val (hlt 1 2 (by decide)) (by
    rw [hget 1, hget 2]
    exact hbc)
  have h23 := horder (i 3).val (i 3).isLt (i 2).val (hlt 2 3 (by decide)) (by
    rw [hget 2, hget 3]
    exact hcd)
  have hend := hbound (i 3).val (i 3).isLt
  omega

private theorem depth3_lower (N m r : ℕ) (hN : 3 ≤ N) (hr : 1 ≤ r)
    (M R : Finset ℕ) {layers : ℕ}
    (had : depth3aAdmissible N m r M R) (hfit : depth3aRunsIn (depth3aCircuit N M R) layers) :
    4 ≤ layers := by
  rcases had with ⟨hM, hR, hd, hmc, hrc⟩
  obtain ⟨j, hj⟩ : R.Nonempty := Finset.card_pos.mp (by omega)
  have hJR := Finset.mem_Icc.mp (hR hj)
  have hjM : j ∉ M := fun h => (Finset.disjoint_left.mp hd) h hj
  let bonds := List.range' 1 (N - 1)
  let D := bonds.filter fun x => x ∉ M
  let A := bonds.filter fun x => x ∈ M ∨ x ∈ R
  let desc := D.reverse.map depth3aBulkSites
  let asc := A.map depth3aBulkSites
  let left : List (Finset ℕ) := [{1}]
  let right : List (Finset ℕ) := [{N}]
  let middle := desc ++ left ++ asc
  have hbond (x : ℕ) (hxl : 1 ≤ x) (hxh : x < N) : x ∈ bonds := by
    simp [bonds, List.mem_range'_1]
    omega
  have jd (x : ℕ) (hl : 1 ≤ x) (hu : x < N) (hm : x ∉ M) : x ∈ D := by
    simp [D, hbond x hl hu, hm]
  have ja (x : ℕ) (hl : 1 ≤ x) (hu : x < N) (hm : x ∈ M ∨ x ∈ R) : x ∈ A := by
    simp [A, hbond x hl hu, hm]
  have ds : D.Pairwise (· < ·) := List.Pairwise.filter _ (List.pairwise_lt_range' 1)
  have asorted : A.Pairwise (· < ·) := List.Pairwise.filter _ (List.pairwise_lt_range' 1)
  have hjd := jd j hJR.1 (by omega) hjM
  have hja := ja j hJR.1 (by omega) (Or.inr hj)
  have sdj : [depth3aBulkSites j] <+ desc :=
    (List.singleton_sublist.mpr (List.mem_reverse.mpr hjd)).map _
  have saj : [depth3aBulkSites j] <+ asc := (List.singleton_sublist.mpr hja).map _
  let L : Finset ℕ := if j = 1 then {1} else depth3aBulkSites (j - 1)
  have hleft : (depth3aBulkSites j ∩ L).Nonempty := by
    by_cases he : j = 1
    · exact ⟨1, by simp [L, he, depth3aBulkSites]⟩
    · have hsub : j - 1 + 1 = j := by omega
      simpa [L, he, hsub] using depth3_overlap_symm (depth3_neighbor_overlap (j - 1))
  have trip : [depth3aBulkSites j, L, depth3aBulkSites j] <+ middle := by
    by_cases he : j = 1
    · simpa [middle, L, he, left, desc, asc] using (sdj.append (List.Sublist.refl left)).append saj
    · have hl : 1 ≤ j - 1 := by omega
      by_cases hm : j - 1 ∈ M
      · have sa := (depth3_sublist_pair asorted (ja (j - 1) hl (by omega) (Or.inl hm))
          hja (by omega)).map depth3aBulkSites
        simpa [middle, L, he, desc, asc] using (sdj.append (List.nil_sublist left)).append sa
      · have sd := (depth3_sublist_pair ds (jd (j - 1) hl (by omega) hm) hjd (by omega)).reverse.map
          depth3aBulkSites
        simpa [middle, L, he, desc, asc] using (sd.append (List.nil_sublist left)).append saj
  by_cases htop : j + 1 = N
  · have hright : (({N} : Finset ℕ) ∩ depth3aBulkSites j).Nonempty :=
      ⟨N, by simp [depth3aBulkSites, htop]⟩
    by_cases hnM : N ∈ M
    · apply depth3_four_layers hfit _ hleft (depth3_overlap_symm hleft) (depth3_overlap_symm hright)
      simpa [depth3aCircuit, hnM, middle, desc, asc, D, A, bonds, left, right] using
        trip.append (List.Sublist.refl right)
    · apply depth3_four_layers hfit _ hright hleft (depth3_overlap_symm hleft)
      simpa [depth3aCircuit, hnM, middle, desc, asc, D, A, bonds, left, right] using
        (List.Sublist.refl right).append trip
  · have hlt : j + 1 < N := by omega
    have hright := depth3_neighbor_overlap j
    by_cases hrM : j + 1 ∈ M
    · have sa := (depth3_sublist_pair asorted hja
         (ja (j + 1) (by omega) hlt (Or.inl hrM)) (by omega)).map depth3aBulkSites
      have four : [depth3aBulkSites j, L, depth3aBulkSites j, depth3aBulkSites (j + 1)] <+ middle := by
        by_cases h₀ : j = 1
        · simpa [middle, L, h₀, left, desc, asc] using (sdj.append (List.Sublist.refl left)).append sa
        · by_cases hm : j - 1 ∈ M
          · have sa' : [j - 1, j, j + 1] <+ A := by
              exact depth3_sublist_triple asorted (ja (j - 1) (by omega) (by omega) (Or.inl hm))
                hja (ja (j + 1) (by omega) hlt (Or.inl hrM)) (by omega) (by omega)
            simpa [middle, L, h₀, desc, asc] using (sdj.append (List.nil_sublist left)).append
              (sa'.map depth3aBulkSites)
          · have sd := (depth3_sublist_pair ds (jd (j - 1) (by omega) (by omega) hm)
              hjd (by omega)).reverse.map depth3aBulkSites
            simpa [middle, L, h₀, desc, asc] using (sd.append (List.nil_sublist left)).append sa
      apply depth3_four_layers hfit _ hleft (depth3_overlap_symm hleft) hright
      by_cases hnM : N ∈ M
      · simpa [depth3aCircuit, hnM, middle, desc, asc, D, A, bonds, left, right] using
          four.trans (List.sublist_append_left middle right)
      · simpa [depth3aCircuit, hnM, middle, desc, asc, D, A, bonds, left, right] using
          four.trans (List.sublist_append_right right middle)
    · have sd := (depth3_sublist_pair ds hjd
          (jd (j + 1) (by omega) hlt hrM) (by omega)).reverse.map depth3aBulkSites
      have four : [depth3aBulkSites (j + 1), depth3aBulkSites j, L, depth3aBulkSites j] <+ middle := by
        by_cases h₀ : j = 1
        · simpa [middle, L, h₀, left, desc, asc] using (sd.append (List.Sublist.refl left)).append saj
        · by_cases hm : j - 1 ∈ M
          · have sa := (depth3_sublist_pair asorted (ja (j - 1) (by omega) (by omega) (Or.inl hm))
              hja (by omega)).map depth3aBulkSites
            simpa [middle, L, h₀, desc, asc] using (sd.append (List.nil_sublist left)).append sa
          · have sd' : [j - 1, j, j + 1] <+ D :=
              depth3_sublist_triple ds (jd (j - 1) (by omega) (by omega) hm) hjd
                (jd (j + 1) (by omega) hlt hrM) (by omega) (by omega)
            simpa [middle, L, h₀, desc, asc] using ((sd'.reverse.map depth3aBulkSites).append
              (List.nil_sublist left)).append saj
      apply depth3_four_layers hfit _ (depth3_overlap_symm hright) hleft (depth3_overlap_symm hleft)
      by_cases hnM : N ∈ M
      · simpa [depth3aCircuit, hnM, middle, desc, asc, D, A, bonds, left, right] using
          four.trans (List.sublist_append_left middle right)
      · simpa [depth3aCircuit, hnM, middle, desc, asc, D, A, bonds, left, right] using
          four.trans (List.sublist_append_right right middle)

private def depth3_descentLayer (j : ℕ) : ℕ := if j % 3 = 1 then 0 else 1

private def depth3_ascentLayer (j : ℕ) : ℕ := if j % 3 = 1 then 2 else 3

private def depth3_ordered (a b : Finset ℕ × ℕ) : Prop :=
  (a.1 ∩ b.1).Nonempty → a.2 < b.2

private theorem depth3_upper (m : ℕ) (hm : 1 ≤ m)
    (M R : Finset ℕ)
    (hM : ∀ j, j ∈ M ↔ j < 3 * m ∧ j % 3 = 2)
    (hR : ∀ j ∈ R, j % 3 = 1) :
    depth3aRunsIn (depth3aCircuit (3 * m) M R) 4 := by
  let N := 3 * m
  let bonds := List.range' 1 (N - 1)
  let desc := (bonds.filter fun j => j ∉ M).reverse
  let asc := bonds.filter fun j => j ∈ M ∨ j ∈ R
  let D := desc.map fun j => (depth3aBulkSites j, depth3_descentLayer j)
  let A := asc.map fun j => (depth3aBulkSites j, depth3_ascentLayer j)
  let L : Finset ℕ × ℕ := ({1}, 1)
  let U : Finset ℕ × ℕ := ({N}, 0)
  let gates := U :: (D ++ L :: A)
  have hN : N % 3 ≠ 2 := by dsimp [N]; omega
  have he : N ∉ M := by
    intro h
    exact hN ((hM N).1 h).2
  have hgates : depth3aCircuit N M R = gates.map Prod.fst := by
    simp [depth3aCircuit, he, gates, U, D, L, A, desc, asc, bonds, List.map_map, List.append_assoc, Function.comp_def]
  have hDesc (j : ℕ) (hj : j ∈ desc) : 1 ≤ j ∧ j < N ∧ j % 3 ≠ 2 := by
    have hh := List.mem_filter.mp (List.mem_reverse.mp hj)
    have hj' := List.mem_range'_1.mp hh.1
    have hjM : j ∉ M := of_decide_eq_true hh.2
    have hl : 1 ≤ j := hj'.1
    have hu : j < N := by omega
    exact ⟨hl, hu, fun h => hjM ((hM j).2 ⟨hu,h⟩)⟩
  have hAsc (j : ℕ) (hj : j ∈ asc) : 1 ≤ j ∧ j < N ∧ (j % 3 = 1 ∨ j % 3 = 2) := by
    have hh := List.mem_filter.mp hj
    have hj' := List.mem_range'_1.mp hh.1
    have hjMR : j ∈ M ∨ j ∈ R := of_decide_eq_true hh.2
    refine ⟨hj'.1, by omega, ?_⟩
    exact hjMR.elim (fun h => Or.inr ((hM j).1 h).2) (fun h => Or.inl (hR j h))
  have hDpair : D.Pairwise depth3_ordered := by
    rw [List.pairwise_map]
    have hOrd : desc.Pairwise (· > ·) :=
      (List.Pairwise.filter (fun j => decide (j ∉ M)) (List.pairwise_lt_range' 1)).reverse
    apply hOrd.imp_of_mem
    intro a b ha hb hab hov
    have h₁ := hDesc a ha
    have h₂ := hDesc b hb
    have hi := depth3_bond_overlap a b hov
    have hd : a = b + 1 := by omega
    have ha' : a % 3 = 1 := by omega
    have hb' : b % 3 ≠ 1 := by omega
    simp [depth3_descentLayer, ha', hb']
  have hApair : A.Pairwise depth3_ordered := by
    rw [List.pairwise_map]
    have hOrd : asc.Pairwise (· < ·) :=
      List.Pairwise.filter (fun j => decide (j ∈ M ∨ j ∈ R)) (List.pairwise_lt_range' 1)
    apply hOrd.imp_of_mem
    intro a b ha hb hab hov
    have h₁ := hAsc a ha
    have h₂ := hAsc b hb
    have hi := depth3_bond_overlap a b hov
    have hd : b = a + 1 := by omega
    have ha' : a % 3 = 1 := by omega
    have hb' : b % 3 ≠ 1 := by omega
    simp [depth3_ascentLayer, ha', hb']
  have hpair : gates.Pairwise depth3_ordered := by
    apply List.pairwise_cons.mpr
    constructor
    · intro g hg
      rcases List.mem_append.mp hg with hd | he'
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hd
        intro hov
        have hi := depth3_point_overlap hov
        have hh := hDesc j hj
        have hmod : N % 3 = 0 := by dsimp [N]; omega
        exfalso
        omega
      · rcases List.mem_cons.mp he' with rfl | ha
        · intro _
          change 0 < 1
          decide
        · obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
          intro _
          simp [U, depth3_ascentLayer]
          split <;> decide
    · apply List.pairwise_append.mpr
      refine ⟨hDpair, List.pairwise_cons.mpr ⟨?_, hApair⟩, ?_⟩
      · intro g hg
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hg
        intro _
        change 1 < depth3_ascentLayer j
        unfold depth3_ascentLayer
        split <;> decide
      · intro g hg b hb
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
        rcases List.mem_cons.mp hb with rfl | ha
        · intro hov
          have hi := depth3_point_overlap (depth3_overlap_symm hov)
          have hlo := (hDesc j hj).1
          have hmod : j % 3 = 1 := by omega
          simp [L, depth3_descentLayer, hmod]
        · obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
          intro _
          change depth3_descentLayer j < depth3_ascentLayer k
          unfold depth3_descentLayer depth3_ascentLayer
          split <;> split <;> decide
  have hsmall : ∀ g ∈ gates, g.2 < 4 := by
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · change 0 < 4
      decide
    rcases List.mem_append.mp hg with hd | he'
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hd
      change depth3_descentLayer j < 4
      unfold depth3_descentLayer
      split <;> decide
    rcases List.mem_cons.mp he' with rfl | ha
    · change 1 < 4
      decide
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    change depth3_ascentLayer j < 4
    unfold depth3_ascentLayer
    split <;> decide
  rw [hgates]
  refine ⟨fun i => (gates.getD i (∅,0)).2, ?_, ?_⟩
  · intro i hi
    have hi' : i < gates.length := by simpa using hi
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'] using
      hsmall gates[i] (List.getElem_mem hi')
  · intro j hj i hi hov
    have hj' : j < gates.length := by simpa using hj
    have hi' : i < gates.length := hi.trans hj'
    have hh := hpair.rel_getElem_of_lt hi' hj' hi
    simp only [depth3_ordered] at hh
    apply hh |> fun hp => by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
        List.getElem?_eq_getElem hj'] using hp (by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
            List.getElem?_eq_getElem hj'] using hov)

theorem wishpool_solution : wishpool_target_prop := by
  intro m r hm hr hmr
  let N := 3 * m
  let M := (Finset.range m).image fun j => 3 * j + 2
  let R := (Finset.range r).image fun j => 3 * j + 1
  have hM (j : ℕ) : j ∈ M ↔ j < N ∧ j % 3 = 2 := by
    change j ∈ (Finset.range m).image (fun k => 3 * k + 2) ↔ _
    rw [Finset.mem_image]
    simp only [Finset.mem_range, N]
    constructor
    · rintro ⟨k,hk,rfl⟩
      omega
    · intro h
      exact ⟨j / 3, by omega, by omega⟩
  have hR (j : ℕ) (hj : j ∈ R) : 1 ≤ j ∧ j < N ∧ j % 3 = 1 := by
    change j ∈ (Finset.range r).image (fun k => 3 * k + 1) at hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    have hk' := Finset.mem_range.mp hk
    dsimp [N]
    omega
  refine ⟨?_, depth3_upper m hm M R hM (fun j hj => (hR j hj).2.2), ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      have := (hM j).1 hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j hj
      have hh := hR j hj
      exact Finset.mem_Icc.mpr ⟨hh.1, by omega⟩
    · rw [Finset.disjoint_left]
      intro j hj hj'
      have a := ((hM j).1 hj).2
      have b := (hR j hj').2.2
      omega
    · rw [Finset.card_image_of_injective _ (by
        intro a b h
        dsimp at h
        omega), Finset.card_range]
    · rw [Finset.card_image_of_injective _ (by
        intro a b h
        dsimp at h
        omega), Finset.card_range]
  · intro M' R' layers had hfit
    exact depth3_lower N m r (by dsimp [N]; omega) hr M' R' had hfit
