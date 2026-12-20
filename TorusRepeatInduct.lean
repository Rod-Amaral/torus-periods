import TorusRepeatRows

/-! Merge the finer rows inductively. Only the prime q enters the oval bound. -/
namespace Torus.Repeat
open Tall
variable {q a p k w n : ℕ}

def slot [NeZero q] (r : ZMod q) (u : Fin w) : Fin (q*w) :=
  ⟨r.val + q*u.val,by
    have le := Nat.mul_le_mul_left q (show u.val+1 ≤ w from u.isLt)
    rw [Nat.mul_add,mul_one] at le
    have := r.val_lt
    omega⟩

theorem slot_mod [NeZero q] (r : ZMod q) (u : Fin w) :
    (↑(slot r u).val : ZMod q) = r := by simp [slot]

theorem slot_inj [NeZero q] {r s : ZMod q} {u v : Fin w} (h : slot r u = slot s v) :
    r = s ∧ u = v := by
  have eq := slot_mod r u
  rw [h,slot_mod] at eq
  subst s
  exact ⟨rfl,Fin.ext (Nat.eq_of_mul_eq_mul_left (NeZero.pos q)
    (Nat.add_left_cancel (show r.val + q*u.val = r.val + q*v.val from congrArg Fin.val h)))⟩

theorem slots [NeZero q] (i : Fin (q*w)) : ∃ r : ZMod q, ∃ u : Fin w, i = slot r u := by
  refine ⟨i.val,⟨i.val/q,(Nat.div_lt_iff_lt_mul (NeZero.pos q)).mpr (by rw [Nat.mul_comm w q]; exact i.isLt)⟩,?_⟩
  apply Fin.ext
  exact (by simp [slot,ZMod.val_natCast,Nat.mod_add_div])

def pt (Y : Fin w → XY p → ℤ) (x : Fin w × XY p) : Point := (x.1.val,Y x.1 x.2)

def Good (n : ℕ) (S : Fin w → Finset (XY p)) (Y : Fin w → XY p → ℤ) : Prop :=
  ∀ i j l : Fin w × XY p, i.2 ∈ S i.1 → j.2 ∈ S j.1 → l.2 ∈ S l.1 →
    i ≠ j → i ≠ l → j ≠ l → Line w n (pt Y i) (pt Y j) (pt Y l) →
    det i.2 j.2 l.2 ≠ 0

def Rigid (w p n : ℕ) : Prop :=
  ∀ (S : Fin w → Finset (XY p)) (Y : Fin w → XY p → ℤ),
    (∀ i, Arc (S i)) → (∀ i, (S i).card = p+1) → Good n S Y → ∀ i j, S i = S j

theorem restrict [NeZero q] (S : Fin (q*w) → Finset (XY p)) (Y : Fin (q*w) → XY p → ℤ)
    (h : Good n S Y) (r : ZMod q) :
    Good n (fun u => S (slot r u)) (fun u => Y (slot r u)) := by
  let L (i : Fin w × XY p) := (slot r i.1,i.2)
  have inj : Function.Injective L := by
    intro i j he
    have eq := Prod.mk.inj he
    exact Prod.ext (slot_inj eq.1).2 eq.2
  intro i j l hi hj hl ij il jl line
  apply h (L i) (L j) (L l) hi hj hl (inj.ne ij) (inj.ne il) (inj.ne jl)
  obtain ⟨b,c,u,v,hx,hy,hz,hw⟩ := line
  have lift (x : Fin w × XY p) (t : ℤ)
      (e : (x.1.val:ℤ)-i.1.val ≡ t*u [ZMOD w]) :
      (pt Y (L x)).1-(pt Y (L i)).1 ≡ t*((q:ℤ)*u) [ZMOD (q*w:ℕ)] := by
    simp only [pt,L,slot,Int.natCast_add,Int.natCast_mul,add_sub_add_left_eq_sub]
    rw [← mul_sub,mul_left_comm t]
    exact e.mul_left'
  exact ⟨b,c,q*u,v,lift _ _ hx,hy,lift _ _ hz,hw⟩

theorem grow (hq : q.Prime) (hp : p.Prime)
    (range : (q = 2 ∧ 29 ≤ p) ∨ (2 < q ∧ 8*q^3 < p))
    (up : tau p p ≤ p+1) (bound : IntersectionBound p)
    (prev : Rigid (q^a) p (q^k)) : Rigid (q*q^a) p (q^k) := by
  classical
  let _ : NeZero q := ⟨hq.ne_zero⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  intro S Y arc size good
  let B (r : ZMod q) := S (slot r (0 : Fin (q^a)))
  have rows (r : ZMod q) (u : Fin (q^a)) : S (slot r u) = B r :=
    prev _ _ (fun x => arc (slot r x)) (fun x => size (slot r x)) (restrict S Y good r) u 0
  let I := {t : ZMod q × XY p // t.2 ∈ B t.1}
  let R (i : I) := i.val.1
  let G (i : I) := i.val.2
  let L (i : I × Fin (q^a)) := (slot (R i.1) i.2, G i.1)
  have inj : Function.Injective L := by
    intro i j he
    have eq := Prod.mk.inj he
    obtain ⟨hr,hu⟩ := slot_inj eq.1
    exact Prod.ext (Subtype.ext (Prod.ext hr eq.2)) hu
  let F (i) := pt Y (L i)
  have mem (i : I × Fin (q^a)) : (L i).2 ∈ S (L i).1 := by
    simp only [L,rows]
    exact i.1.property
  have safe : Safe p (q*q^a) (q^k) Finset.univ G F := by
    intro i j l _ _ _ ij il jl
    exact good (L i) (L j) (L l) (mem i) (mem j) (mem l) (inj.ne ij) (inj.ne il) (inj.ne jl)
  have fx (i : I × Fin (q^a)) : ((F i).1 : ZMod q) = R i.1 := by
    rw [show (F i).1 = ((slot (R i.1) i.2).val : ℤ) from rfl, Int.cast_natCast,slot_mod]
  have hs (r) : B r = (part Finset.univ R r).image G := by
    ext z
    constructor
    · intro hz
      exact Finset.mem_image.mpr ⟨⟨(r,z),hz⟩,mem_part.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩
    · intro hz
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
      rw [← (mem_part.mp hi).2]
      exact i.property
  have eq := merge hq hp range up bound F safe fx hs
    (fun r => arc (slot r 0)) (fun r => size (slot r 0))
  intro i j
  obtain ⟨r,u,rfl⟩ := slots i
  obtain ⟨s,v,rfl⟩ := slots j
  rw [rows,rows,eq r s]

theorem rigid (hq : q.Prime) (hp : p.Prime)
    (range : (q = 2 ∧ 29 ≤ p) ∨ (2 < q ∧ 8*q^3 < p))
    (up : tau p p ≤ p+1) (bound : IntersectionBound p) (a k : ℕ) :
    Rigid (q^a) p (q^k) := by
  induction a with
  | zero =>
    rw [pow_zero]
    intro S Y _ _ _ i j
    rw [Subsingleton.elim i j]
  | succ a ih =>
    rw [pow_succ']
    exact grow hq hp range up bound ih

#print axioms rigid
end Torus.Repeat
