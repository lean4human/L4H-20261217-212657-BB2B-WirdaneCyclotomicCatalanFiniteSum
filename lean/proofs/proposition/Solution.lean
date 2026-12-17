import Target
import Mathlib

open scoped BigOperators
open Finset


private def earlierSmaller {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin n) :
    Finset (Fin n) :=
  univ.filter fun x => x < v ∧ π.symm x < π.symm v

private def rank {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin n) : ℕ :=
  (earlierSmaller π v).card

private lemma mem_earlierSmaller {n : ℕ} (π : Equiv.Perm (Fin n)) (v x : Fin n) :
    x ∈ earlierSmaller π v ↔ x < v ∧ π.symm x < π.symm v := by
  simp [earlierSmaller]

private lemma earlierSmaller_card_le {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin n) :
    rank π v ≤ v.val := by
  have h : earlierSmaller π v ⊆ Iio v := by
    intro x hx
    exact mem_Iio.mpr ((mem_earlierSmaller π v x).mp hx).1
  simpa [rank] using card_le_card h

private lemma rank_monotone {n : ℕ} (π : Equiv.Perm (Fin n))
    (hπ : wirdaneAvoids312 π) : Monotone (rank π) := by
  intro u v huv
  apply card_le_card
  intro x hx
  obtain ⟨hx, hpos⟩ := (mem_earlierSmaller π u x).mp hx
  refine (mem_earlierSmaller π v x).mpr ⟨hx.trans_le huv, ?_⟩
  rcases eq_or_lt_of_le huv with rfl | huv
  · exact hpos
  by_contra! h
  have hne : π.symm x ≠ π.symm v := fun he => (hx.trans huv).ne (π.symm.injective he)
  have hstrict : π.symm v < π.symm x := lt_of_le_of_ne h (Ne.symm hne)
  apply hπ (π.symm v) (π.symm x) (π.symm u) hstrict hpos
  simpa only [Equiv.apply_symm_apply] using And.intro hx huv

private lemma avoids_of_rank_monotone {n : ℕ} (π : Equiv.Perm (Fin n))
    (hm : Monotone (rank π)) : wirdaneAvoids312 π := by
  intro i j l hij hjl h
  let a := π i
  let b := π j
  let c := π l
  have hba : b < c := h.1
  have hca : c < a := h.2
  let good (m : ℕ) := ∃ v : Fin n, v.val = m ∧ c < v ∧ π.symm v < j
  have hex : ∃ m, good m := ⟨a.val, a, rfl, hca, by simpa [a] using hij⟩
  obtain ⟨u, hu, hcu, hpu⟩ := Nat.find_spec hex
  let v : Fin n := ⟨u.val - 1, by omega⟩
  have hvu : v < u := by
    change u.val - 1 < u.val
    have hpos : c.val < u.val := hcu
    omega
  have hcv : c ≤ v := by
    change c.val ≤ u.val - 1
    exact Nat.le_sub_one_of_lt hcu
  have hbv : b < v := hba.trans_le hcv
  have hjv : j < π.symm v := by
    have hne : π.symm v ≠ j := by
      intro he
      apply hbv.ne
      simpa [b] using (congrArg π he).symm
    refine lt_of_le_of_ne (le_of_not_gt ?_) (Ne.symm hne)
    intro hpv
    rcases eq_or_lt_of_le hcv with he | hlt
    · exact (not_lt_of_ge hjl.le) (by simpa [← he, c] using hpv)
    · exact Nat.find_min hex (show v.val < Nat.find hex by rw [← hu]; exact hvu)
        ⟨v, rfl, hlt, hpv⟩
  have hsub : earlierSmaller π u ⊆ earlierSmaller π v := by
    intro x hx
    obtain ⟨hxu, hpxu⟩ := (mem_earlierSmaller π u x).mp hx
    refine (mem_earlierSmaller π v x).mpr ⟨?_, (hpxu.trans hpu).trans hjv⟩
    have hxv : x ≤ v := by
      change x.val ≤ u.val - 1
      exact Nat.le_sub_one_of_lt hxu
    exact lt_of_le_of_ne hxv fun he => by
      subst x
      exact (lt_asymm hjv) (hpxu.trans hpu)
  have hbmem : b ∈ earlierSmaller π v :=
    (mem_earlierSmaller π v b).mpr ⟨hbv, by simpa [b] using hjv⟩
  have hbmiss : b ∉ earlierSmaller π u := by
    intro hmem
    have hbj : j < π.symm u := by
      simpa [b] using ((mem_earlierSmaller π u b).mp hmem).2
    exact (lt_asymm hpu) hbj
  have hss : earlierSmaller π u ⊂ earlierSmaller π v :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => hbmiss (he ▸ hbmem)⟩
  exact (not_lt_of_ge (hm hvu.le)) (card_lt_card hss)

private def insertedMap {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    Fin (n + 1) → Fin (n + 1) :=
  Fin.lastCases p fun x => p.succAbove (σ x)

private noncomputable def insertPosition {n : ℕ} (p : Fin (n + 1))
    (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective (insertedMap p σ) (by
    constructor
    · intro x y
      refine Fin.lastCases ?_ (fun a => ?_) x <;> refine Fin.lastCases ?_ (fun b => ?_) y
      · simp
      · simp [insertedMap, (Fin.succAbove_ne p (σ b)).symm]
      · simp [insertedMap, Fin.succAbove_ne]
      · simp [insertedMap, Fin.succAbove_right_injective.eq_iff]
    · intro y
      by_cases hy : y = p
      · exact ⟨Fin.last n, by simpa [insertedMap] using hy.symm⟩
      · obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hy
        exact ⟨(σ.symm z).castSucc, by simp [insertedMap]⟩)

private lemma insertPosition_last {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    insertPosition p σ (Fin.last n) = p := by
  change insertedMap p σ (Fin.last n) = p
  simp [insertedMap]

private lemma insertPosition_castSucc {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n))
    (i : Fin n) : insertPosition p σ i.castSucc = p.succAbove (σ i) := by
  change insertedMap p σ i.castSucc = p.succAbove (σ i)
  simp [insertedMap]

private lemma rank_last {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) :
    rank π (Fin.last n) = (π.symm (Fin.last n)).val := by
  rw [← Fin.card_Iio (π.symm (Fin.last n))]
  apply Finset.card_bij (fun x _ => π.symm x)
  · intro x hx
    exact mem_Iio.mpr ((mem_earlierSmaller π _ x).mp hx).2
  · intro x _ y _ h
    exact π.symm.injective h
  · intro i hi
    refine ⟨π i, (mem_earlierSmaller π _ (π i)).mpr ⟨?_, by simpa using mem_Iio.mp hi⟩,
      π.symm_apply_apply i⟩
    apply lt_of_le_of_ne (Fin.le_last _)
    intro hh
    have hpos : i = π.symm (Fin.last n) := by simpa using congrArg π.symm hh
    exact (mem_Iio.mp hi).ne hpos

private lemma rank_insert_castSucc {n : ℕ} (p : Fin (n + 1)) (π : Equiv.Perm (Fin n))
    (i : Fin n) : rank (insertPosition p π.symm).symm i.castSucc = rank π i := by
  symm
  apply Finset.card_bij (fun x _ => x.castSucc)
  · intro x hx
    obtain ⟨hv, hp⟩ := (mem_earlierSmaller π i x).mp hx
    refine (mem_earlierSmaller _ _ _).mpr ⟨by simpa using hv, ?_⟩
    simpa [insertPosition_castSucc] using (Fin.strictMono_succAbove p hp)
  · intro x _ y _ h
    exact Fin.castSucc_injective _ h
  · intro y hy
    obtain ⟨hv, hp⟩ := (mem_earlierSmaller _ _ _).mp hy
    have hy' : y ≠ Fin.last n := (hv.trans i.castSucc_lt_last).ne
    obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq hy'
    rw [Fin.succAbove_last] at hx
    subst y
    refine ⟨x, (mem_earlierSmaller π i x).mpr ⟨by simpa using hv, ?_⟩, rfl⟩
    simpa [insertPosition_castSucc, (Fin.strictMono_succAbove p).lt_iff_lt] using hp

private def RankCode (n : ℕ) := (v : Fin n) → Fin (v.val + 1)

private def encode {n : ℕ} (π : Equiv.Perm (Fin n)) : RankCode n :=
  fun v => ⟨rank π v, Nat.lt_succ_of_le (earlierSmaller_card_le π v)⟩

private lemma encode_surjective (n : ℕ) : Function.Surjective (encode (n := n)) := by
  induction n with
  | zero =>
    intro c
    exact ⟨Equiv.refl _, funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro c
    let restricted : RankCode n := fun i => c i.castSucc
    obtain ⟨π, hπ⟩ := ih restricted
    let p : Fin (n + 1) := c (Fin.last n)
    refine ⟨(insertPosition p π.symm).symm, funext ?_⟩
    apply Fin.lastCases
    · apply Fin.ext
      change rank (insertPosition p π.symm).symm (Fin.last n) = p.val
      rw [rank_last]
      exact congrArg Fin.val (insertPosition_last p π.symm)
    · intro i
      apply Fin.ext
      change rank (insertPosition p π.symm).symm i.castSucc = (c i.castSucc).val
      rw [rank_insert_castSucc]
      exact congrArg Fin.val (congrFun hπ i)

private noncomputable instance (n : ℕ) : Fintype (RankCode n) :=
  inferInstanceAs (Fintype ((v : Fin n) → Fin (v.val + 1)))

private lemma rankCode_card (n : ℕ) : Fintype.card (RankCode n) = n.factorial := by
  change Fintype.card ((v : Fin n) → Fin (v.val + 1)) = n.factorial
  simp only [Fintype.card_pi, Fintype.card_fin]
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.prod_univ_castSucc, Nat.factorial_succ, ← ih, mul_comm]; rfl

private lemma encode_bijective (n : ℕ) : Function.Bijective (encode (n := n)) := by
  apply (Fintype.bijective_iff_surjective_and_card _).2
  exact ⟨encode_surjective n, by rw [rankCode_card, Fintype.card_perm, Fintype.card_fin]⟩

private def indexOf {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin n) : Fin n :=
  ⟨rank π v, (earlierSmaller_card_le π v).trans_lt v.isLt⟩

private lemma mem_admissible_iff {n k : ℕ} (j : Fin (n + 1) → Fin (n + 1)) :
    j ∈ wirdaneAdmissibleIndices (n + 1) k ↔
      (∀ v, j v ≤ v) ∧ (j (Fin.last n)).val ≤ k ∧ Monotone j := by
  simp only [wirdaneAdmissibleIndices, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hb, hm⟩
    exact ⟨fun v => (hb v).1, (hb _).2, hm⟩
  · rintro ⟨hb, hk, hm⟩
    refine ⟨fun v => ⟨hb v, ?_⟩, hm⟩
    have hle : (j v).val ≤ (j (Fin.last n)).val := hm (Fin.le_last v)
    exact hle.trans hk

private lemma mem_cumulative_iff {n k : ℕ} (π : Equiv.Perm (Fin (n + 1))) :
    π ∈ wirdaneCumulative312 (n + 1) k ↔
      wirdaneAvoids312 π ∧ (π.symm (Fin.last n)).val ≤ k := by
  simp only [wirdaneCumulative312, mem_filter, mem_univ, true_and]
  apply and_congr_right
  intro _
  constructor
  · intro h
    exact h (π.symm (Fin.last n)) (by simp)
  · intro h v hv
    have he : π v = Fin.last n := Fin.ext (by simpa using Nat.add_right_cancel hv)
    have hpos : v = π.symm (Fin.last n) := by simpa using congrArg π.symm he
    simpa [hpos] using h

private lemma index_mem_iff {n k : ℕ} (π : Equiv.Perm (Fin (n + 1))) :
    indexOf π ∈ wirdaneAdmissibleIndices (n + 1) k ↔
      π ∈ wirdaneCumulative312 (n + 1) k := by
  rw [mem_admissible_iff, mem_cumulative_iff]
  have hbound : ∀ v, indexOf π v ≤ v := earlierSmaller_card_le π
  have hlast : (indexOf π (Fin.last n)).val = (π.symm (Fin.last n)).val := rank_last π
  rw [hlast]
  exact ⟨fun ⟨_, hk, hm⟩ => ⟨avoids_of_rank_monotone π hm, hk⟩,
    fun ⟨ha, hk⟩ => ⟨hbound, hk, rank_monotone π ha⟩⟩

private lemma index_injective (n : ℕ) : Function.Injective (indexOf (n := n)) := by
  intro π σ h
  apply (encode_bijective n).injective
  funext v
  apply Fin.ext
  have hv := congrArg (fun i : Fin n => i.val) (congrFun h v)
  exact hv

private lemma index_surjective_on_admissible {n k : ℕ} {j : Fin (n + 1) → Fin (n + 1)}
    (hj : j ∈ wirdaneAdmissibleIndices (n + 1) k) :
    ∃ π ∈ wirdaneCumulative312 (n + 1) k, indexOf π = j := by
  have hb := (mem_admissible_iff j).mp hj |>.1
  let c : RankCode (n + 1) := fun v => ⟨(j v).val, Nat.lt_succ_of_le (hb v)⟩
  obtain ⟨π, hπ⟩ := encode_surjective (n + 1) c
  have he : indexOf π = j := by
    funext v
    apply Fin.ext
    have hv := congrArg (fun i : Fin (v.val + 1) => i.val) (congrFun hπ v)
    exact hv
  exact ⟨π, (index_mem_iff π).mp (he.symm ▸ hj), he⟩

private lemma fiber_inversions_card {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin n) :
    ((wirdaneInversionPairs π).filter fun ij => π ij.1 = v).card =
      v.val - rank π v := by
  have hsub : earlierSmaller π v ⊆ Iio v := by
    intro x hx
    exact mem_Iio.mpr ((mem_earlierSmaller π v x).mp hx).1
  have hc : (Iio v \ earlierSmaller π v).card = v.val - rank π v := by
    simp [card_sdiff_of_subset hsub, rank]
  rw [← hc]
  apply Finset.card_bij (fun ij _ => π ij.2)
  · intro ij hij
    simp only [wirdaneInversionPairs, mem_filter, mem_univ, true_and] at hij
    refine mem_sdiff.mpr ⟨mem_Iio.mpr (hij.2 ▸ hij.1.2), ?_⟩
    intro hm
    have hp := ((mem_earlierSmaller π v (π ij.2)).mp hm).2
    rw [← hij.2] at hp
    exact (lt_asymm hij.1.1) (by simpa using hp)
  · intro ij hij kl hkl h
    simp only [wirdaneInversionPairs, mem_filter, mem_univ, true_and] at hij hkl
    exact Prod.ext (π.injective (hij.2.trans hkl.2.symm)) (π.injective h)
  · intro x hx
    obtain ⟨hxv, hmiss⟩ := mem_sdiff.mp hx
    have hval : x < v := mem_Iio.mp hxv
    have hne : π.symm x ≠ π.symm v := fun e => hval.ne (π.symm.injective e)
    have hpos : π.symm v < π.symm x := by
      refine lt_of_le_of_ne (le_of_not_gt ?_) hne.symm
      exact fun hp => hmiss ((mem_earlierSmaller π v x).mpr ⟨hval, hp⟩)
    refine ⟨(π.symm v, π.symm x), ?_, π.apply_symm_apply x⟩
    simp [wirdaneInversionPairs, hpos, hval]

private lemma total_inversions_eq {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (wirdaneInversionPairs π).card = ∑ v : Fin n, (v.val - (indexOf π v).val) := by
  calc
    _ = ∑ v : Fin n, ((wirdaneInversionPairs π).filter fun ij => π ij.1 = v).card :=
      card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    _ = _ := sum_congr rfl (fun v _ => fiber_inversions_card π v)

private lemma specialized_weight {n μ : ℕ} (π : Equiv.Perm (Fin n)) (hμ : 0 < μ) :
    (∏ r ∈ range μ, wirdaneCyclotomicRoot μ ^
      ((wirdaneInversionPairs π).filter fun ij => wirdaneInversionResidue π μ ij = r).card) =
      wirdaneCyclotomicRoot μ ^ (∑ v : Fin n, (v.val - (indexOf π v).val)) := by
  rw [prod_pow_eq_pow_sum, ← total_inversions_eq]
  congr 1
  exact (card_eq_sum_card_fiberwise (fun ij _ =>
    mem_range.mpr (Nat.mod_lt ((π ij.1).val + 1) hμ))).symm


theorem wishpool_solution : wishpool_target_prop := by
  intro n k μ hn _ hμ
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  unfold wirdaneCyclotomicEntry
  apply Finset.sum_bij (fun π _ => indexOf π)
  · intro π hπ
    exact (index_mem_iff π).mpr hπ
  · intro π _ σ _ h
    exact index_injective _ h
  · intro j hj
    obtain ⟨π, hπ, he⟩ := index_surjective_on_admissible hj
    exact ⟨π, hπ, he⟩
  · intro π _
    exact specialized_weight π hμ
