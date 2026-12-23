import TorusFiveArborPoolThreshold
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

namespace Majority
variable {S T₀:Finset (ZMod (p^k))} {A₁ B₁ C₁:Point} {σ:ι→κ}

namespace Rays
variable {F:ι→Point} {M:Finset ι} {θ:ZMod (p^k)}

namespace Fan
open Torus.Compression.Sums
variable {F₀ G:ι→ℤ} {I J K E:Finset ι} {α β γ δ μ ν ξ:ZMod p} {c₀ t₀:ℤ}

namespace Offset
variable {F₁ F₂ F₃:ι→ZMod p} {N e b₀:ℕ} {u₀ v₀ w₀ l₀:ℤ}

namespace Pool
variable {L:ι→ℤ} {T:Finset ι}

namespace Full
variable {F₁₁:ι→ℤ} {R₁:Finset ι}

namespace Threshold
variable {S:Finset ι} {c:ℕ}

namespace Example
variable {x y z:ℕ×ℕ}

def rest (p k h:ℕ):Finset ℕ:=(range (p^k)).filter (fun t=>¬p^h∣t)
def left (p k h:ℕ):Finset ℕ:=insert 0 (rest p k h)
def col (a:ℕ) (I:Finset ℕ):Finset (ℕ×ℕ):=I.image (Prod.mk a)
def grid (p k h r:ℕ):Finset (ℕ×ℕ):=
  insert (p^h,0) (col 0 (left p k h)∪col 1 (rest p k r))

def addr (x:ℕ×ℕ):ℤ:=x.1
def valAt (x:ℕ×ℕ):ℤ:=x.2

theorem col_count (a:ℕ) (I:Finset ℕ):(col a I).card=I.card:=
  card_image_of_injective _ fun _ _ H=>congrArg Prod.snd H

theorem rest_count (B:h+r=k):(rest p k h).card+p^r=p^k:=by
  let f:=fun i:ℕ=>i*p^h
  have P:0<p^h:=pow_pos (Fact.out:p.Prime).pos _
  have E:((range (p^k)).filter (fun t=>p^h∣t))=(range (p^r)).image f:=by
    ext x
    rw [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨X,i,rfl⟩
      rw [←B,pow_add] at X
      exact ⟨i,mem_range.mpr (Nat.lt_of_mul_lt_mul_left X),mul_comm _ _⟩
    rintro ⟨i,I,rfl⟩
    rw [←B,pow_add]
    exact ⟨by rw [mul_comm];exact Nat.mul_lt_mul_of_pos_right (mem_range.mp I) P,
      dvd_mul_left _ _⟩
  have T:=card_filter_add_card_filter_not (s:=range (p^k)) (fun t=>p^h∣t)
  rw [E,card_image_of_injective _ (fun _ _ H=>Nat.eq_of_mul_eq_mul_right P H),
    card_range,card_range] at T
  rw [rest,add_comm]
  exact T

theorem mem_col {I:Finset ℕ}:x∈col a I ↔ x.1=a ∧ x.2∈I:=by
  rcases x with ⟨x,y⟩
  simp [col,and_comm,eq_comm]

omit [Fact p.Prime] in
theorem mem_grid:x∈grid p k h r ↔
    (x.1=p^h ∧ x.2=0) ∨ (x.1=0 ∧ x.2∈left p k h) ∨ (x.1=1 ∧ x.2∈rest p k r):=by
  simp only [grid,mem_insert,Prod.ext_iff,mem_union,mem_col]

theorem big (H:0<h):2≤p^h:=(Fact.out:p.Prime).two_le.trans (by
  simpa only [pow_one] using Nat.pow_le_pow_right (Fact.out:p.Prime).pos (show 1≤h from H))

theorem total (H:0<h) (B:h+r=k):(grid p k h r).card+p^h+p^r=2*p^k+2:=by
  have T:=big (p:=p) H
  have D:Disjoint (col 0 (left p k h)) (col 1 (rest p k r)):=by
    simp only [disjoint_left,mem_col];intro x;omega
  have Q:(p^h,0)∉col 0 (left p k h)∪col 1 (rest p k r):=by
    simp only [mem_union,mem_col];omega
  rw [grid,card_insert_of_notMem Q,card_union_of_disjoint D,col_count,col_count,left,
    card_insert_of_notMem (by simp [rest])]
  have:=rest_count (p:=p) B
  have:=rest_count (p:=p) (show r+h=k by omega)
  omega

#print axioms total

end Example

end Threshold

end Full

end Pool

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
