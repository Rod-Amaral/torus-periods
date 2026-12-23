import TorusFiveSyncFlat
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k:ℕ} {z:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}

theorem Feasible.last_change (ha:3≤a) (h:Feasible 2 (a+1) (2*(a+1)-1) z) :
    ¬Prefix 2 (a+1) a z := by
  intro b
  let W (x:ℕ) := (z x-z 0)/2^a
  have rep (x:ℕ) (hx:x<2^(a+1)) : 2^a*W x=z x-z 0 :=
    Int.mul_ediv_cancel' (b _ (by positivity) x hx)
  let g (i:Fin (2^(a+1))) : Point := (↑i.val,W i.val)
  have cap : Cap (2^(a+1)) (2^a) g := by
    intro i j k ij ik jk
    rintro ⟨r,s,t,u,rx,ry,sx,sy⟩
    have move {v:Fin (2^(a+1))} {l:ℤ} (hy:W v.val-W i.val ≡ l*u [ZMOD (2^a:ℕ)]) :
        (2:ℤ)*z v.val-2*z i.val ≡ l*(2^(a+1)*u) [ZMOD (2^(2*(a+1)-1):ℕ)] := by
      have eq : (2:ℤ)*z v.val-2*z i.val=2^(a+1)*(W v.val-W i.val) := by
        rw [pow_succ' (2:ℤ),mul_assoc,mul_sub ((2:ℤ)^a),rep _ v.isLt,rep _ i.isLt]
        ring
      rw [eq,mul_left_comm l,show 2*(a+1)-1=a+1+a by omega,pow_add,Nat.cast_mul,
        Nat.cast_pow,Nat.cast_ofNat]
      exact hy.mul_left'
    exact h.free _ i.isLt _ j.isLt _ k.isLt (fun e => ij (Fin.ext e)) (fun e => ik (Fin.ext e))
      (fun e => jk (Fin.ext e)) ⟨r,s,t,2^(a+1)*u,rx,move ry,sx,move sy⟩
  have low := le_tau (by positivity) (show HasCap (2^(a+1)) (2^a) (2^(a+1)) from ⟨g,cap⟩)
  rw [transpose_tau (by positivity) (by positivity)] at low
  conv at low => lhs; rw [pow_succ']
  have lim := full_lower (a:=a) (b:=a+1) Nat.prime_two (by omega)
    (le_antisymm (tau_bound _ _) low)
  simp only [floorExp,ite_true] at lim
  omega

#print axioms Feasible.last_change
end Torus.Pencil
