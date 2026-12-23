import TorusFiveStripUnion
namespace Torus.Strips
open Finset
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {u : ZMod q} {z : ZMod p} {V : Finset I}

theorem Family.distance (a : Family f V u z) (h : Grid q p f)
    (lo : q<p) (big : (q-2)*p ≤ V.card) (many : p-2 ≤ (sparse p f V).card) :
    2*q<p+13 := by
  have b := a.few_holes h lo big
  have d := missing_bound many
  by_contra! e
  have q2 := Nat.sub_add_cancel h.left.le
  have p2 := Nat.sub_add_cancel h.right.le
  have v : (q-2)*p+2*p=q*p := by rw [←add_mul,q2]
  have w : (p-2+2)*(p-2+2)=p*p := by rw [p2]
  have m : (p-2)*p+2*p=p*p := by rw [←add_mul,p2]
  nlinarith [Nat.mul_le_mul_right p e]

theorem Grid.distance (h : Grid q p f) (large : 10≤q) (gap : q+4≤p)
    (near : p<2*q) : 2*q<p+13 := by
  obtain ⟨V,u,z,sz,all⟩ := h.large (by omega) near
  have a : Family f V u z := all
  have n : p-2+q*q ≤ (q-2)*p := by
    have e : (q-2)*p+2*p=q*p := by rw [←add_mul,Nat.sub_add_cancel h.left.le]
    have m := Nat.mul_le_mul_left (q-3) gap
    have b : q-3+3=q := by omega
    nlinarith [congrArg (fun x => x*p) b,congrArg (fun x => x*q) b,Nat.sub_add_cancel h.right.le]
  have := a.many_sparse h
  exact a.distance h (by omega) sz (by omega)

#print axioms Grid.distance
end Torus.Strips
