module
public import TraversalDS.Census
public import TraversalDS.Widths

/-! Numeric form of the interval partition recurrence. Both first and
last names use one less forbidden formation. Middle names cost at most
two per coarse incidence plus one per physical column. -/
@[expose] public section
namespace TraversalDS.Matrix
open Classical Finset
noncomputable section
variable {β : Type} [LinearOrder β] {M : Matrix β}

def Tariff (M : Matrix β) (a d : Nat) := M.mass ≤ a*M.names.card+d*M.cols.card

theorem tariff_mono {a d b e} (fee : M.Tariff a d) (name : a≤b) (cols : d≤e) : M.Tariff b e :=
  Nat.le_trans fee (Nat.add_le_add (Nat.mul_le_mul_right _ name) (Nat.mul_le_mul_right _ cols))

namespace Grouping
variable (Q : Grouping M)

private theorem sum_tariff (xs : Nat→Finset Int) (A D : Nat)
    (each : ∀i∈Q.labels,(Q.on (xs i) i).Tariff A D) :
    (∑i∈Q.labels,(Q.on (xs i) i).mass)≤A*(∑i∈Q.labels,(xs i).card)+D*M.cols.card := by
  have h := Finset.sum_le_sum each
  change (∑i∈Q.labels,(Q.on (xs i) i).mass)≤
    ∑i∈Q.labels,(A*(xs i).card+D*(Q.band i).card) at h
  rwa [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,Q.band_census] at h

theorem combine (A D S T B V U : Nat)
    (loc : ∀i∈Q.labels,(Q.on (Q.locals i) i).Tariff A D)
    (first : ∀i∈Q.labels,(Q.on (Q.starts i) i).Tariff S T)
    (last : ∀i∈Q.labels,(Q.on (Q.ends i) i).Tariff S T)
    (middle : ∀i∈Q.labels,(Q.on (Q.mids i) i).Safe 3)
    (upper : Q.coarse.mass ≤ B*Q.globalNames.card+V)
    (name : 2*S+2*B≤A) (column : (D+2*T+1)*M.cols.card+2*V≤U) :
    M.mass≤A*M.names.card+U := by
  have full := Q.split_mass
  have le := Q.sum_tariff Q.locals A D loc
  have fe := Q.sum_tariff Q.starts S T first
  have ee := Q.sum_tariff Q.ends S T last
  have me := Q.sum_tariff Q.mids 2 1 (fun i mi=>by
    simpa [Tariff] using (Q.on (Q.mids i) i).three (middle i mi))
  have ss := Nat.mul_le_mul_left S Q.starts_census
  have es := Nat.mul_le_mul_left S Q.ends_census
  have ms := Nat.mul_le_mul_left 2 Q.middle_census
  have localPaid := Nat.mul_le_mul_left A Q.local_census
  have globalPaid := Nat.mul_le_mul_right Q.globalNames.card name
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_one,Nat.one_mul] at localPaid globalPaid column me
  omega

theorem four (safe : M.Safe 4) (A D B V U : Nat)
    (loc : ∀i∈Q.labels,(Q.on (Q.locals i) i).Tariff A D)
    (upper : Q.coarse.mass≤B*Q.globalNames.card+V)
    (name : 4+2*B≤A) (column : (D+3)*M.cols.card+2*V≤U) :
    M.mass≤A*M.names.card+U := by
  exact Q.combine A D 2 1 B V U loc
    (fun i _=>by simpa [Tariff] using (Q.on (Q.starts i) i).three (Q.safe_start safe (by decide) i))
    (fun i _=>by simpa [Tariff] using (Q.on (Q.ends i) i).three (Q.safe_end safe (by decide) i))
    (fun i _=>(Q.on (Q.mids i) i).safe_mono (Q.safe_mid (k:=2) safe (by decide) i) (by decide))
    upper name (by simpa [Nat.add_assoc] using column)

theorem five (safe : M.Safe 5) (A D S T B V U : Nat)
    (loc : ∀i∈Q.labels,(Q.on (Q.locals i) i).Tariff A D)
    (first : ∀i∈Q.labels,(Q.on (Q.starts i) i).Tariff S T)
    (last : ∀i∈Q.labels,(Q.on (Q.ends i) i).Tariff S T)
    (upper : Q.coarse.mass≤B*Q.globalNames.card+V)
    (name : 2*S+2*B≤A) (column : (D+2*T+1)*M.cols.card+2*V≤U) :
    M.mass≤A*M.names.card+U :=
  Q.combine A D S T B V U loc first last (fun i _=>Q.safe_mid safe (by decide) i) upper name column

#print axioms five
end Grouping
end
end TraversalDS.Matrix
