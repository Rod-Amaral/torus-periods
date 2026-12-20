import TorusPowerRows

/-! A group of labels repeated equally often can be tested after any partition
into as many fine slices as copies. -/
namespace Torus.Repeat
open Tall
variable {p w : ℕ} {ι : Type}

/-- Within a set with no collinear projected triples, all projections are
distinct as soon as there are at least three indices. -/
theorem inject {α : Type} (G : α → XY p) (V : Finset α)
    (ok : ∀ i ∈ V, ∀ j ∈ V, ∀ l ∈ V, i ≠ j → i ≠ l → j ≠ l → det (G i) (G j) (G l) ≠ 0)
    (big : 3 ≤ V.card) : Set.InjOn G (V : Set α) := by
  classical
  intro i hi j hj he
  by_contra ij
  have lt : ({i,j} : Finset α).card < V.card := by simp [ij]; omega
  obtain ⟨l,hl,n⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at n
  apply ok _ hi _ hj _ hl ij (Ne.symm n.1) (Ne.symm n.2)
  rw [he]
  simp [det]

theorem slice [NeZero w] (hp : p.Prime) (up : tau p p ≤ p+1)
    (U : Finset ι) (G : ι → XY p) (W : ι × Fin w → ZMod w)
    (ok : ∀ i j l : ι × Fin w, i.1 ∈ U → j.1 ∈ U → l.1 ∈ U →
      W i = W j → W i = W l → i ≠ j → i ≠ l → j ≠ l →
      det (G i.1) (G j.1) (G l.1) ≠ 0) :
    U.card ≤ p+1 ∧ (3 ≤ U.card → Arc (U.image G) ∧ (U.image G).card = U.card) := by
  classical
  by_cases hu : 3 ≤ U.card
  case neg => exact ⟨by have := hp.two_le; omega,fun he => (hu he).elim⟩
  let V := U ×ˢ (Finset.univ : Finset (Fin w))
  have large : ∃ t : ZMod w, U.card ≤ (part V W t).card := by
    by_contra! h
    have low : (∑ t, (part V W t).card) < ∑ _ : ZMod w, U.card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun t _ => h t)
    have tot : (∑ t, (part V W t).card) = V.card := by
      simpa only [part,Finset.mem_univ,Finset.filter_true] using
        Finset.sum_card_fiberwise_eq_card_filter V Finset.univ W
    rw [tot] at low
    simp [V,Nat.mul_comm] at low
  obtain ⟨t,ht⟩ := large
  let A := part V W t
  let H : ι × Fin w → XY p := fun i => G i.1
  have sub (i) (hi : i ∈ A) : i.1 ∈ U := (Finset.mem_product.mp (mem_part.mp hi).1).1
  have fine (i) (hi : i ∈ A) (j) (hj : j ∈ A) (l) (hl : l ∈ A) (ij : i ≠ j)
      (il : i ≠ l) (jl : j ≠ l) : det (H i) (H j) (H l) ≠ 0 :=
    ok i j l (sub i hi) (sub j hj) (sub l hl)
      ((mem_part.mp hi).2.trans (mem_part.mp hj).2.symm)
      ((mem_part.mp hi).2.trans (mem_part.mp hl).2.symm) ij il jl
  have arc : Arc (A.image H) := by
    intro x hx y hy z hz xy xz yz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hz
    exact fine _ hi _ hj _ hl (fun e => xy (congrArg H e))
      (fun e => xz (congrArg H e)) (fun e => yz (congrArg H e))
  have inc : A.image H ⊆ U.image G := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨i.1,sub i hi,rfl⟩
  have hcard : (A.image H).card = A.card := Finset.card_image_of_injOn (inject H A fine (hu.trans ht))
  have eq := Finset.eq_of_subset_of_card_le inc
    (Finset.card_image_le.trans (ht.trans hcard.ge))
  have size : (U.image G).card = U.card := le_antisymm Finset.card_image_le
    (by rw [← eq,hcard];exact ht)
  rw [eq] at arc
  refine ⟨?_,fun _ => ⟨arc,size⟩⟩
  rw [← size]
  apply le_trans _ up
  apply le_tau hp.pos
  let e := (Finset.equivFin (U.image G)).symm
  let g (i : Fin (U.image G).card) : Point := ((e i).val.1.val,(e i).val.2.val)
  have he (i) : xy p (g i) = (e i).val := by
    let _ : NeZero p := ⟨hp.ne_zero⟩
    simp [xy,g]
  have inj : Function.Injective (fun i => (e i).val) :=
    fun _ _ h => e.injective (Subtype.ext h)
  refine ⟨g,?_⟩
  intro i j k ij ik jk line
  rw [plane_det hp,he,he,he] at line
  exact arc _ (e i).property _ (e j).property _ (e k).property
    (inj.ne ij) (inj.ne ik) (inj.ne jk) line

end Torus.Repeat
