import TorusFiveArborWeftPeriods
namespace Torus.Pencil.Stagger
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b g x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {r:ZMod 3}

def quota (k g:ℕ):ℕ:=(3^k-1)/2^(g+1)+1

theorem one_block {S:Finset ℕ} (T:S⊆range (3^(j+k+1)))
    (Q:∀y∈S,∀v∈S,y≡v [MOD 3^(j+1)*2^(g+1)]):
    S.card≤quota k g:=by
  let h:=3^(j+1)*2^(g+1)
  have H:0<h:=by unfold h;positivity
  rw [←card_range (quota k g)]
  apply card_le_card_of_injOn (fun x=>x/h)
  · intro x X
    change x∈S at X
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul H]
    apply lt_of_lt_of_le (mem_range.mp (T X))
    unfold h quota
    rw [add_right_comm,pow_add,mul_left_comm]
    apply Nat.mul_le_mul_left
    have V:3^k-1<((3^k-1)/2^(g+1)+1)*2^(g+1):=
      (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
    omega
  intro x X y Y E
  have K:x%h=y%h:=Q x X y Y
  have V:=Nat.mod_add_div x h
  change x/h=y/h at E
  rw [K,E,Nat.mod_add_div] at V
  exact V.symm

theorem index_limit (Q:3^j*2^g<3^(j+k+1)):g<2*(k+1):=by
  rw [add_assoc,pow_add] at Q
  have V:2^g<2^(2*(k+1)):=(Nat.lt_of_mul_lt_mul_left Q).trans_le (enough k)
  by_contra! L
  exact V.not_ge (Nat.pow_le_pow_right (by decide) L)

def cell (a j d:ℕ) (r:F) (x:ℕ):Finset ℕ:=
  (range (3^(a+1))).filter fun y=>Exact 3 j ((y:ℤ)-x) ∧
    matchAt 3 d j r ((y:ℤ)-x) (code a y-code a x)

theorem cell_sub (a j d:ℕ) (r:F) (x:ℕ):cell a j d r x⊆range (3^(a+1)):=filter_subset _ _

theorem one_index (X:x<3^(a+1)) (R:r≠0) (W:d+j=a+(a+1)*g)
    (Y:y∈cell a j d r x):Exact 2 g ((y:ℤ)-x):=by
  obtain ⟨U,E,M⟩:=mem_filter.mp Y
  obtain ⟨l,_,V,L⟩:=hit_index X (mem_range.mp U) R E M
  have :l=g:=Nat.eq_of_mul_eq_mul_left (by omega:0<a+1) (Nat.add_left_cancel (L.symm.trans W))
  exact this ▸ V
end Torus.Pencil.Stagger
