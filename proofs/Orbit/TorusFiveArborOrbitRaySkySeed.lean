import TorusFiveArborOrbitRaySkyProof
namespace Torus.Duplex.Sky
open Fill Finset Dusk
open scoped Classical
noncomputable section
variable {q k d n h:ℕ} [Fact q.Prime]
local notation "F" => ZMod q
variable {u v w:ZMod q}

abbrev Pool (k d:ℕ):=Shade (k+(d+1))

def inside (k:ℕ) (i:Shade (d+1)):Pool k d:=
  ⟨2^k*i.val,by rw [pow_add 2 k (d+1)];exact Nat.mul_lt_mul_of_pos_left i.isLt (by positivity)⟩

def small (d:ℕ) (i:Fin k):Pool k d:=
  ⟨2^i.val,Nat.pow_lt_pow_right (by decide:1<2) (by omega)⟩

def edge (k d:ℕ):Pool k d:=inside k ⟨1,Nat.one_lt_two_pow (by omega)⟩

def tag (k:ℕ) (i:Shade d):Pool k d:=
  inside k ⟨2*i.val,by rw [pow_succ',two_mul,two_mul];omega⟩

def spares (k d:ℕ):Finset (Pool k d):=
  ((univ.image (inside (d:=d) k)) ∪ (univ.image (small (k:=k) d)))ᶜ

theorem inside_inj (k d:ℕ):Function.Injective (inside (d:=d) k):=by
  intro i j E
  have H:2^k*i.val=2^k*j.val:=congrArg Fin.val E
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by positivity) H)

theorem small_inj (k d:ℕ):Function.Injective (small (k:=k) d):=by
  intro i j E
  have H:2^i.val=2^j.val:=congrArg Fin.val E
  exact Fin.ext (Nat.pow_right_injective (by decide:2≤(2:ℕ)) H)

theorem tag_inj (k d:ℕ):Function.Injective (tag (d:=d) k):=by
  intro i j E
  have H:2*i.val=2*j.val:=congrArg Fin.val (inside_inj k d E)
  exact Fin.ext (by omega)

theorem edge_val (k d:ℕ):(edge k d).val=2^k:=mul_one _

theorem edge_ne (k d:ℕ):edge k d≠0:=by
  intro E
  have H:=edge_val k d
  rw [E,Fin.val_zero] at H
  exact (Nat.ne_of_gt (show 0<2^k by positivity)) H.symm

end
end Torus.Duplex.Sky
