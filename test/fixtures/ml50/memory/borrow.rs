fn main() {
    let mut owner = Box::new(11);
    let first = &*owner;
    let second = &*owner;
    assert_eq!(*first, 11);
    #[cfg(conflict)]
    let unique = &mut *owner;
    println!("{}", *second);
    #[cfg(not(conflict))]
    let unique = &mut *owner;
    *unique = 42;
    println!("{}", *unique);
    println!("{}", *owner);
}
