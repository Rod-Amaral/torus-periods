import TorusFiveStripCurve
namespace Torus.Strips
open Finset
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable (S : Sheet q p f)

def Sheet.out := univ.filter (fun i => S.tag i≠S.z)

omit [Fintype I] in
theorem Sheet.other {x : Q} (hx : x∈S.out) (c : P) :
    ∑ t:P, S.value t c x = ∑ r:P, high q (f (S.key x r)) := by
  have ne := sub_ne_zero.mpr (mem_filter.mp hx).2
  have inj : Function.Injective (fun t:P => c+t*(S.tag x-S.z)) :=
    fun _ _ e => mul_right_cancel₀ ne (add_left_cancel e)
  exact sum_bij (fun t _ => c+t*(S.tag x-S.z)) (fun _ _ => mem_univ _)
    (fun _ _ _ _ e => inj e) (fun u _ => by
      obtain ⟨t,ht⟩ := Finite.surjective_of_injective inj u
      exact ⟨_,mem_univ t,ht⟩) (fun _ _ => rfl)

theorem Sheet.equal (h : Grid q p f) (many : 2<S.out.card) (c d : P) (x : Q) :
    ∑ t:P, S.value t c x = ∑ t:P, S.value t d x := by
  obtain ⟨a,b,k,e⟩ := S.sum_quad h c
  obtain ⟨u,v,w,g⟩ := S.sum_quad h d
  have zero (i) (hi : i∈S.out) : (a-u)*i^2+(b-v)*i+(k-w)=0 := by
    have same := (S.other hi c).trans (S.other hi d).symm
    linear_combination same - e i + g i
  obtain ⟨ea,eb,ek⟩ := Paired.eq_quad many zero
  rw [e,g,sub_eq_zero.mp ea,sub_eq_zero.mp eb,sub_eq_zero.mp ek]

theorem Sheet.freeze (h : Grid q p f) (ne : q≠p) (many : 2<S.out.card)
    {i : Q} (hi : S.tag i=S.z) (c : P) :
    high q (f (S.key i c))=high q (f (S.key i 0)) := by
  have nz : (p:Q)≠0 := mt (ZMod.natCast_eq_zero_iff p q).mp
    (fun d => ne ((Nat.prime_dvd_prime_iff_eq (Tree.prime q) (Tree.prime p)).mp d))
  apply mul_left_cancel₀ nz
  simpa only [Sheet.value,Sheet.pick,hi,sub_self,mul_zero,add_zero,sum_const,card_univ,
    ZMod.card,nsmul_eq_mul] using S.equal h many c 0 i

#print axioms Sheet.freeze
end Torus.Strips
