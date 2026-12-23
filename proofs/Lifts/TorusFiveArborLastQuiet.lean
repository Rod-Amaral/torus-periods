import TorusFiveArborLastGood
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

open Torus.Compression.Pivot.Majority.Rays.Fan.Tall
variable {h e : ℕ}

namespace Last
variable {c u v w : ℕ}

variable {α β γ ξ η : ZMod p}

variable {f:ℕ→ZMod p→ZMod p}

open Torus.Pencil.Arbor.Depth

theorem quiet_prefix (L:Lip p z) (K:Prefix p m m z):Quiet p m z:=by
  induction m generalizing z with
  | zero=>exact zero_quiet p z
  | succ m ih=>exact all_quiet L K.flat fun i=>ih (L.sub i) (K.down L i)

theorem split_slot (X:x<p^(m+1)):∃u<p^m,∃α:ZMod p,x=slot p m u α:=by
  have P:0<p^m:=Nat.pow_pos (prime p).pos
  have B:x/p^m<p:=by rw [Nat.div_lt_iff_lt_mul P,mul_comm,←pow_succ];exact X
  refine ⟨x%p^m,Nat.mod_lt _ P,↑(x/p^m),?_⟩
  rw [slot,ZMod.val_natCast,Nat.mod_eq_of_lt B,Nat.mod_add_div]

theorem single (L:Lip p z) (B:¬live m (paint p m z)):
    DecidedBy p (m+1) m (m+1) z:=by
  intro x X y Y V
  obtain ⟨u,U,α,rfl⟩:=split_slot X
  obtain ⟨v,W,β,rfl⟩:=split_slot Y
  have E:=slot_same U W (α:=α) (β:=β) V
  subst v
  apply equal_tint (L V)
  exact Classical.byContradiction fun N=>B ⟨u,U,β,α,N⟩

theorem single_zoom (O:2<p) (H:Feasible p (m+1) n z) (K:Prefix p (m+1) m z)
    (B:¬live m (paint p m z)) (V:¬Prefix p (m+1) (m+1) z):
    ∃x<p^m,Good p m (m+1) z x:=by
  have D:=single H.lip B
  cases m with
  | zero=>exact (V (fun x X y Y=>D x X y Y (by simp))).elim
  | succ m=>
    obtain ⟨u,U,n',w,_,F,E⟩:=earlyZoom (a:=0) (k:=m) O
      (by simpa using H : Feasible p (0+m+2) n z) (by simpa using K : Prefix p (0+m+2) (m+1) z)
      (by simpa using V) (by omega) (by simpa using D)
    obtain ⟨α,β,N,T⟩:=Good.start (m:=0) F O (x:=0) (by simp)
    simp only [slot,pow_zero,one_mul,zero_add] at T
    have Q (α:ZMod p):α.val<p^(0+1):=by simpa using ZMod.val_lt α
    refine ⟨u,U,α,β,N,?_⟩
    rw [slot,slot,E _ (Q α) _ (Q β)]
    rw [show m+1+(m+1+1+1)=m+1+1+(m+1)+1 by omega,pow_succ]
    rw [pow_one] at T
    exact mul_dvd_mul_left _ T

end Last

end Torus.Chain.Canopy
