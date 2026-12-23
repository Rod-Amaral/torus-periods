import TorusFiveWarpBatch
namespace Torus.Refine.Warp
open Digits Interleave
variable {a b d m n k p q t j r l x y z:ℕ} {u v w:ℤ}

def width (k:ℕ):=Nat.sqrt (4*k+3)+1
def remaining (l k:ℕ):=l-Nat.log 2 (2*(k-2))
def fast (l:ℕ):=remaining l (steps l)+time (width (steps l))+1
def total (l:ℕ):=min (steps l+max 3 l) (fast l)

theorem enough (hk:6≤k) : 2≤width k ∧ 2*(k+1)≤span (width k):=by
  have t:4*k+3<width k*width k:=Nat.lt_succ_sqrt _
  have g:2≤width k:=by nlinarith
  refine ⟨g,le_trans ?_ (reached g)⟩
  unfold tri
  rw [mul_add (width k),mul_one]
  omega

theorem finish (hk:6≤k) : 2^l≤2*((k-2)*2^remaining l k+3):=by
  let d:=Nat.log 2 (2*(k-2))
  have a:2^d≤2*(k-2):=Nat.pow_log_le_self _ (by omega)
  have f:2^l≤2^d*2^remaining l k:=by
    rw [←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold remaining d;omega
  have e:=f.trans (Nat.mul_le_mul_right _ a)
  rw [mul_assoc] at e
  omega

theorem run (hm:0<m) (hr:2≤r) (hk:6≤k) (bill:2*(k+1)≤span r)
    (sieve:m≤2^(2^(2*k-3))) (stop:m≤4^((k-2)*2^n+3)) :
    tau m (m^(n+time r+1))=2*m:=by
  have cost:4^(k+1)≤2^span r*1:=by
    rw [show 4=2^2 by decide,←pow_mul,mul_one]
    exact Nat.pow_le_pow_right (by decide) bill
  have clear:=batch hm hr (cascade hm (by positivity) (by decide) (Nat.coprime_one_left m)
    hk cost sieve stop)
  exact le_antisymm (tau_bound _ _) (le_tau hm (full hm clear))

theorem fast_all (hm:0<m) (wide:m≤2^(2^l)) : tau m (m^fast l)=2*m:=by
  have lo : 6≤steps l:=le_max_left _ _
  obtain ⟨a,b⟩:=enough lo
  apply run hm a lo b
  · exact wide.trans (Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide) (by unfold steps;omega)))
  rw [show 4=2^2 by decide,←pow_mul]
  exact wide.trans (Nat.pow_le_pow_right (by decide) (finish lo))

theorem below (hm:0<m) (wide:m≤2^(2^l)) : tau m (m^total l)=2*m:=by
  unfold total
  rcases le_total (steps l+max 3 l) (fast l) with e|e
  · rw [min_eq_left e];exact uniform hm wide
  rw [min_eq_right e]
  exact fast_all hm wide

#print axioms below
end Torus.Refine.Warp
