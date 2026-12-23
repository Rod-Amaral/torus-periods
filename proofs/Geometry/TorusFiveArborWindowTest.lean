import TorusFiveArborWindowPack
namespace Torus.Branch
open Finset
open scoped Classical
variable {p a b k h r m n:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι:Type} {X Y Z:ι→ℤ} {V:Finset ι} {E:ι→ι→ι→Prop} {i j l:ι}

def values {m:ℕ} (f:ι→ZMod m) (i:ι):ℤ:=(f i).val

theorem finiteWindow (Y:ι→ℤ) (V:Finset ι) (a:ℕ) :
    ∃f:ι→ZMod (p^a),Same p a V Y (values f):=by
  refine ⟨fun i=>(Y i:ZMod (p^a)),?_⟩
  intro i _
  unfold values
  rw [←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,ZMod.natCast_zmod_val]

/-- At each step, the chosen labels have a fixed number of digits,
    independent of the height remaining. -/
def Test (p a:ℕ) (X:ι→ℤ) (E:ι→ι→ι→Prop):ℕ→ℕ→Finset ι→(ι→ℤ)→Prop
  | 0,_,V,_=>Leaves E V
  | b+1,k,V,Y=>∃f:ι→ZMod (p^a),
    Same p k V Y (values f) ∧ Cross p a (b+1) X (values f) E V ∧
    ∀r:ZMod p, Test p a X E b (a-1) (child p V (values f) r) (tail p (values f))

theorem spec (ha:0<a) (hk:k≤a):Test p a X E b k V Y ↔
    ∃Z,Same p k V Y Z ∧ Safe p a b X Z E V:=by
  induction b generalizing k V Y with
  | zero=>
    rw [Test]
    exact ⟨fun L=>⟨Y,fun _ _=>Int.ModEq.refl _,zero.mpr L⟩,fun ⟨_,_,G⟩=>zero.mp G⟩
  | succ b ih=>
    obtain ⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero ha.ne'
    rw [Test]
    simp only [Nat.succ_sub_one]
    constructor
    · rintro ⟨f,K,G,T⟩
      have U:=fun r=>(ih (Nat.le_succ a) (V:=child p V (values f) r)
        (Y:=tail p (values f))).mp (T r)
      choose W R Q using U
      have D:=close R
      refine ⟨pack p (values f) W,fun i h=>(K _ h).trans (D.sub _ hk i h),
        split.mpr ⟨G.transfer ha D,?_⟩⟩
      intro r
      rw [←D.branch_eq ha r]
      apply (Q r).transfer
      intro i hi
      rw [pack_tail hi]
    rintro ⟨Z,J,L⟩
    obtain ⟨f,Q⟩:=finiteWindow (p:=p) Z V (a+1)
    obtain ⟨B,T⟩:=split.mp L
    refine ⟨f,fun i h=>(J _ h).trans (Q.sub _ hk i h),B.transfer ha Q,?_⟩
    intro r
    rw [←Q.branch_eq ha r]
    exact (ih (Nat.le_succ a)).mpr ⟨tail p Z,fun _ h=>(Q.desc r _ h).symm,T r⟩

theorem root (ha:0<a):Test p a X E b 0 V (fun _=>0) ↔
    ∃Z,Safe p a b X Z E V:=by
  rw [spec ha (Nat.zero_le a)]
  exact ⟨fun ⟨Z,_,L⟩=>⟨Z,L⟩,fun ⟨Z,L⟩=>⟨Z,fun _ _=>by simp [Int.ModEq],L⟩⟩

#print axioms spec
#print axioms root

end Torus.Branch
