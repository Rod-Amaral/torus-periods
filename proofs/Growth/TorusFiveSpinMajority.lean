import TorusFiveSpinRate
namespace Torus.Mirror.Spin
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}
open Torus.Chord Polynomial
variable {D:Curve p}

theorem Closed.former_majority (g:Closed D S T) (hd:0<d) (big:former_threshold d≤p)
    (few:(exceptions D).card≤2) (cmp:T.card≤S.card) (many:p≤d*S.card) :
    3*p<4*S.card := by
  obtain ⟨e,pe,wide,room⟩:=select hd big
  have huge:=(former_threshold_simple hd).trans big
  have hp:2<p:=by nlinarith
  have pr:1≤rate d:=by unfold rate width;exact Nat.succ_le_of_lt (by positivity)
  have size:4*(e+2)≤S.card:=by
    by_contra! h
    have w:=Nat.mul_le_mul_right (32*(4*(12*(2*(4*(e+2))+2))))
      (show 1≤d^2 by nlinarith)
    have j:=Nat.mul_le_mul_left d w
    nlinarith only [j,room,many,Nat.mul_lt_mul_of_pos_left h hd,show 0<d by omega,
      show 0<d*e by positivity]
  have od:2*(p/2)+1=p:=by
    obtain ⟨k,w⟩:=(Tree.prime p).odd_of_ne_two hp.ne'
    omega
  let U:=T.filter (fun v=>loss S (flip D v)≤4*(e+2))
  have mass:p≤2*d*U.card:=by
    have c:S.card≤2*U.card:=g.most hp od pr big wide pe cmp size
    nlinarith only [Nat.mul_le_mul_left d c,many]
  have nz (t:F) (ht:t∈U) := g.right t (mem_filter.mp ht).1
  obtain ⟨y,ne,le,w⟩:=pool_exists nz few mass huge
  apply scale ne le (fun t h=>(mem_filter.mp h).2.2.1) _ w many room
  intro t ht
  obtain ⟨a,_,_,b⟩:=mem_filter.mp ht
  exact ⟨nz _ a,nz _ b,(mem_filter.mp a).2,(mem_filter.mp b).2⟩

#print axioms Closed.former_majority

theorem Closed.majority (g:Closed D S T) (hd:0<d) (big:threshold d≤p)
    (few:(exceptions D).card≤2) (cmp:T.card≤S.card) (many:p≤d*S.card) :
    3*p<4*S.card := by
  obtain ⟨e,pe,wide,room⟩:=Pivot.budget hd big many
  have huge:=(Pivot.basic d).trans big
  have hp:2<p:=by nlinarith
  have pr:1≤Pivot.rate d:=by unfold Pivot.rate;omega
  have size:4*(e+2)≤S.card:=by omega
  have od:2*(p/2)+1=p:=by
    obtain ⟨k,w⟩:=(Tree.prime p).odd_of_ne_two hp.ne'
    omega
  let U:=T.filter (fun v=>loss S (Spin.flip D v)≤4*(e+2))
  obtain ⟨cutoff,sq⟩:=max_le_iff.mp (show Pivot.bound d≤p from big)
  have mass:p≤2*d*U.card:=by
    have c:S.card≤2*U.card:=Pivot.small_loss g hp od pr cutoff wide pe cmp size
    nlinarith only [Nat.mul_le_mul_left d c,many]
  have nz (t:F) (ht:t∈U) := g.right t (mem_filter.mp ht).1
  obtain ⟨y,ne,le,w⟩:=pool_exists nz few mass huge
  apply Pivot.scale ne le (fun t h=>(mem_filter.mp h).2.2.1) _ w sq room
  intro t ht
  obtain ⟨a,_,_,b⟩:=mem_filter.mp ht
  exact ⟨nz _ a,nz _ b,(mem_filter.mp a).2,(mem_filter.mp b).2⟩

#print axioms Closed.majority

end
end Torus.Mirror.Spin
