import TorusPencilSlopes

/-! A set of p+2 affine points with only horizontal triples. -/
namespace Torus.Needle
open Finset Polynomial Torus.Tree Torus.Pencil
noncomputable section
variable {p : ℕ} [Fact p.Prime] {ι : Type}

theorem full :
    factors (univ : Finset (ZMod p)) id = (1 - X^(p-1) : (ZMod p)[X]) := by
  have e : (univ : Finset (ZMod p)) = insert 0 (units p) := by
    ext x; simp [mem_units];exact Classical.em _
  rw [e,←full_prod,factors,prod_insert (by simp [mem_units])]
  simp [factors]

theorem empty_coeff (s : Finset ι) (g : ι → ZMod p) (inj : Set.InjOn g ↑s)
    {n : ℕ} (size : n + s.card = p+1) (hn : n < p-1) :
    h s g n = 0 := by
  let t := (univ : Finset (ZMod p)) \ s.image g
  let A := factors s g
  let B := factors t id
  have sub : s.image g ⊆ (univ : Finset (ZMod p)) := subset_univ _
  have he : B * A = 1 - X^(p-1) := by
    have eq : A = factors (s.image g) id := by
      unfold A factors
      rw [prod_image inj]
      rfl
    rw [eq,← full]
    exact prod_sdiff sub
  have hv : X^(p-1) ∣ A^p - 1 :=
    dvd_trans (pow_dvd_pow _ (Nat.sub_le _ _)) (vanish s g)
  have div : X^(p-1) ∣ A^(p-1)-B := by
    have m : X^(p-1) ∣ B*A - 1 := by rw [he,sub_right_comm,sub_self,zero_sub];simp
    have e : A^(p-1)-B = B * (A^p - 1) - (B*A - 1)*A^(p-1) := by
      rw [sub_mul,one_mul,mul_assoc B A,← pow_succ',Nat.sub_one_add_one (prime p).ne_zero]
      ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right hv _) (dvd_mul_of_dvd_left m _)
  have lo := X_pow_dvd_iff.mp div n hn
  have bl : B.natDegree < n := by
    apply (deg_factors t id).trans_lt
    unfold t
    have H := card_le_card sub
    rw [card_image_of_injOn inj,card_univ,ZMod.card] at H
    rw [card_sdiff_of_subset sub,card_univ,ZMod.card,card_image_of_injOn inj]
    omega
  rw [coeff_sub,coeff_eq_zero_of_natDegree_lt bl,sub_zero] at lo
  exact lo


variable [Fintype ι]
def fiber (f : ι → ZMod p) (y : ZMod p) := univ.filter (fun j => f j = y)
def rest (f : ι → ZMod p) (y : ZMod p) := univ.filter (fun j => f j ≠ y)

omit [Fact p.Prime] in
theorem sizes (f : ι → ZMod p) (y : ZMod p) :
    (fiber f y).card+(rest f y).card=Fintype.card ι := by
  simpa only [fiber,rest,card_univ] using
    (card_filter_add_card_filter_not (s:=univ) (fun j => f j = y))

def leanSlope (x y:ι→ZMod p) (i j:ι) := (y i-y j)⁻¹*(x i-x j)

structure ArraySet (x y:ι→ZMod p) : Prop where
  size : Fintype.card ι=p+2
  rows : 3≤(univ.image y).card
  horizontal : ∀ v, Set.InjOn x ↑(fiber y v)
  distinct : ∀ i, Set.InjOn (leanSlope x y i) ↑(rest y (y i))

variable {x y:ι→ZMod p}

theorem ArraySet.two (A:ArraySet x y) {v} (hv:v∈univ.image y) : 2≤(fiber y v).card := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  have le : (rest y (y i)).card ≤ p := by
    rw [←card_image_of_injOn (A.distinct i)]
    simpa [ZMod.card] using card_le_univ ((rest y (y i)).image (leanSlope x y i))
  have := sizes y (y i)
  have := A.size
  omega

end
end Torus.Needle
