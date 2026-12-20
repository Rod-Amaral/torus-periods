import TorusArc

namespace Torus

theorem plane_det {p : ℕ} (hp : p.Prime) (x y z : Point) :
    Line p p x y z ↔ det (xy p x) (xy p y) (xy p z) = 0 := by
  rw [plane_line hp, det, sub_eq_zero]
  rfl

theorem split_aux {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hlt : q < p) (k : ℕ) :
    Nat.Coprime (q*q^k) (p*p) := by
  have hc := (Nat.coprime_primes hq hp).mpr hlt.ne
  exact (hc.mul_left (hc.pow_left k)).mul_right (hc.mul_left (hc.pow_left k))

theorem slice_arc {ι : Type} [Fintype ι] {q p k : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hlt : q < p) (upper : tau p p ≤ p+1) (f : ι → Point) (cap : Cap (q*p) (q^k*p) f)
    (s : Finset ι) (localLine : ∀ i ∈ s, ∀ j ∈ s, ∀ l ∈ s, Line q (q^k) (f i) (f j) (f l)) :
    s.card ≤ p+1 ∧ (3 ≤ s.card → Arc (s.image (fun i => xy p (f i))) ∧
        (s.image (fun i => xy p (f i))).card = s.card) := by
  classical
  have ok (i) (hi : i ∈ s) (j) (hj : j ∈ s) (l) (hl : l ∈ s)
      (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) : ¬ Line p p (f i) (f j) (f l) :=
    fun e => cap i j l ij il jl ((split (split_aux hq hp hlt k) _ _ _).mpr
      ⟨localLine i hi j hj l hl,e⟩)
  constructor
  · let e := (Finset.equivFin s).symm
    have inj : Function.Injective (fun i => (e i).val) :=
      fun _ _ he => e.injective (Subtype.ext he)
    apply le_trans _ upper
    apply le_tau hp.pos
    exact ⟨fun i => f (e i), fun i j l ij il jl =>
      ok _ (e i).property _ (e j).property _ (e l).property (inj.ne ij) (inj.ne il) (inj.ne jl)⟩
  intro size
  constructor
  · intro x hx y hy z hz ne₁ ne₂ ne₃
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hz
    rw [Ne, ← plane_det hp]
    exact ok _ hi _ hj _ hl (by rintro rfl; contradiction)
      (by rintro rfl; contradiction) (by rintro rfl; contradiction)
  · apply Finset.card_image_of_injOn
    intro i hi j hj he
    change xy p (f i) = xy p (f j) at he
    by_contra ij
    have lt : ({i,j} : Finset ι).card < s.card := by simp [ij]; omega
    obtain ⟨l,hl,n⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at n
    apply ok _ hi _ hj _ hl ij (Ne.symm n.1) (Ne.symm n.2)
    rw [plane_det hp,he]
    simp [det]

end Torus
