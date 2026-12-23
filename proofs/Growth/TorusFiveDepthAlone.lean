import TorusFiveDepthBase
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}

theorem constant_limit (h:Feasible 3 (a+2) (n+1) z) (w:¬Quiet 3 (a+1) (child z i)) (flat:¬Active (root 3 z))
    (v:¬Active (root 3 (child z i))) (nr:r≠0) (j:T) :
    cross 1 1 r z i j.val≤1 := by
  have B:=fixed_low (Lip.sub h.lip i) v a
  have d:=h.live_half w (d:=1) (by decide) B nr
  have s:=B.cross_eq h.lip (Nat.pow_pos (by decide:0<3) (n:=a+1))
    (put_lt j (Nat.pow_pos (by decide:0<3) (n:=a))) r
  rw [s,scale_cross h.lip flat,pow_succ'] at d
  rw [←mul_assoc] at d
  have:=Nat.le_of_mul_le_mul_right d (Nat.pow_pos (by decide:0<3))
  omega

theorem common_value (h:Feasible 3 (a+2) (n+1) z) (w:¬Quiet 3 (a+1) (child z i)) (flat:¬Active (root 3 z))
    (v:¬Active (root 3 (child z i))) (li:l≠i) (si:s≠i) (sl:s≠l)
    (ut:u≠t) (e:color z l u=color z l t) (j:T) : color z l t=color z i j := by
  by_contra ne
  let r:=(color z l t-color z i j)/(l-i)
  have nr:r≠0:=div_ne_zero (sub_ne_zero.mpr ne) (sub_ne_zero.mpr li)
  have m:=constant_limit h w flat v nr j
  have g:color z i j+r*(l-i)=color z l t:=by
    unfold r
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr li)]
    ring
  rw [hits h.lip flat li si sl j r,g] at m
  have:=at_least t u ut e
  omega

theorem unique_hit (h:Feasible 3 (a+2) (n+1) z) (w:¬Quiet 3 (a+1) (child z i)) (flat:¬Active (root 3 z))
    (v:¬Active (root 3 (child z i))) (li:l≠i) (si:s≠i) (sl:s≠l)
    (act:Active (root 3 (child z s))) (ut:u≠t) (e:color z l u=color z l t) :
    ∃r:T,r≠0 ∧ cross 1 1 r z l t.val=1 := by
  obtain ⟨j,k,kj,m⟩:=(h.restrict s).duplicate (by decide)
  have f:=common_value h w flat v li si sl ut e
  have g:=common_value h w flat v si li sl.symm kj m
  have non:∃w:T,color z s w≠color z s j:=by
    obtain ⟨b,c,hb⟩:=act
    by_cases v:color z s b=color z s j
    · exact ⟨c,fun a=>hb (v.trans a.symm)⟩
    exact ⟨b,v⟩
  obtain ⟨w,nw⟩:=non
  have diff:color z s w≠color z l t:=by rw [f 0,←g 0];exact nw
  let r:=(color z s w-color z l t)/(s-l)
  have nr:r≠0:=div_ne_zero (sub_ne_zero.mpr diff) (sub_ne_zero.mpr sl)
  have same:color z l t+r*(s-l)=color z s w:=by
    unfold r
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr sl)]
    ring
  refine ⟨r,nr,?_⟩
  have zero:freq z i (color z l t+r*(i-l))=0:=by
    apply sum_eq_zero
    intro x _
    rw [←f x]
    have b:=mul_ne_zero nr (sub_ne_zero.mpr li.symm)
    simp [b]
  rw [hits h.lip flat sl li.symm si.symm t r,same,at_one j k w kj m nw,zero,add_zero]

def Live (z:ℕ→ℤ) := ∀i:T,¬Quiet 3 2 (child z i)
variable (B:funded n z) (h:Feasible 3 3 (n+7) z) (flat:¬Active (root 3 z))
include B h flat

theorem funded.some_flat : ∃i:T,¬Active (root 3 (child z i)) := by
  by_contra! act
  obtain ⟨H⟩:=label_exists h act
  obtain ⟨i,⟨u,v⟩,le⟩:=(H.result h flat).1
  have P (r:T) (nr:r≠0) (pos:0<core (frequent H) (single H) i r) :
      3≤core (frequent H) (single H) i r := by
    have f:cross 1 1 r z i (H.A i).val≠0:=by rw [H.cross h.lip flat];exact pos.ne'
    have g:=B.low_cross h flat (act i) (H.diff i) (H.same i) nr f
    rw [H.cross h.lip flat] at g
    exact g
  have:=P 1 (by decide) u
  have:=P 2 (by decide) v
  omega

variable (live:Live z)
include live
theorem funded.lone (y:Active (root 3 (child z l))) (g:Active (root 3 (child z s))) : s=l := by
  by_contra sl
  obtain ⟨i,u⟩:=B.some_flat h flat
  have li:l≠i:=by rintro rfl;contradiction
  have si:s≠i:=by rintro rfl;contradiction
  obtain ⟨t,j,jt,e⟩:=(h.restrict l).duplicate (by decide)
  obtain ⟨r,nr,w⟩:=unique_hit (a:=1) h (live i) flat
    u li si sl g jt e
  have:=B.low_cross h flat y jt e nr (show cross 1 1 r z l t.val≠0 by omega)
  omega

theorem funded.alone (act:Active (root 3 (child z i))) (tj:t≠j) (same:color z i t=color z i j)
    (nr:r≠0) : cross 1 1 r z i j.val=0 := by
  have M (l s:T) (li:l≠i) (si:s≠i) (sl:s≠l) :
      freq z l (color z i j+r*(l-i))=0:=by
    apply sum_eq_zero
    intro k _
    apply ite_eq_right
    intro f
    have d:¬Active (root 3 (child z l)):=fun u=>li (B.lone h flat live act u)
    have g:=common_value (a:=1) h (live l) flat
      d li.symm sl si tj same k
    exact mul_ne_zero nr (sub_ne_zero.mpr li) (by rw [←add_right_inj (color z i j),add_zero,←f,g])
  have li:i+1≠i:=by simp
  have si:i-1≠i:=by simp
  have sl:i-1≠i+1:=(by decide:∀i:T,i-1≠i+1) i
  rw [hits h.lip flat li si sl j r,M _ _ li si sl,M _ _ si li sl.symm]

omit B h flat live in
theorem funded.pressure (B:funded n z) (h:Feasible 3 3 (n+7) z) (flat:¬Active (root 3 z))
    (live:Live z) (act:Active (root 3 (child z i))) (tj:t≠j) (same:color z i t=color z i j) :
    pressed n (child z i) j := by
  intro x hx d hd le r nr
  have Q (s:T) (ns:s≠0) :load 3 1 s z (put i (put j x))=3*load 2 1 s (child z i) (put j x):=by
    rw [load_step h.lip,scale_cross h.lip flat,B.alone h flat live act tj same ns,zero_mul,zero_add]
  have g:=B _ (put_lt i (put_lt j hx)) d hd le r nr
  have v:=gap_branch h.lip i 2 d (put j x) r
  obtain ⟨s,w⟩:=(h.restrict i).slot act tj same
  have k:=w x hx
  have L:=(k.branch h).2.1
  have a:=load_any (d:=0) (r:=(1:T)) h.free (put_lt i (put_lt j hx)) (by decide)
  have b:=load_any (d:=0) (r:=(2:T)) h.free (put_lt i (put_lt j hx)) (by decide)
  rw [early,Q 1 (by decide),Q 2 (by decide)] at g
  norm_num at L a b v
  rcases (by decide:∀r:T,r≠0→ r=1 ∨ r=2) s k.1 with rfl|rfl <;> omega

#print axioms funded.pressure

end Torus.Pencil.Trio.Deeper
